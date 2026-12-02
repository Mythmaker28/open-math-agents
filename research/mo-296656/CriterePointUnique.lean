import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace CriterePointUnique

universe u

def BasicallyDisconnected (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ f : C(X, ℝ), IsOpen (closure {x : X | f x ≠ 0})

def HasCountableInjectiveWeight (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ φ : X → (ℕ → ℝ), Continuous φ ∧ Function.Injective φ

def UniqueNonIsolatedPoint (X : Type u) [TopologicalSpace X] (p : X) : Prop :=
  ¬ IsOpen ({p} : Set X) ∧ ∀ x : X, x ≠ p → IsOpen ({x} : Set X)

lemma uniqueNonIsolatedPoint_iff_set_eq (X : Type u) [TopologicalSpace X] (p : X) :
    UniqueNonIsolatedPoint X p ↔ {x : X | ¬ IsOpen ({x} : Set X)} = {p} := by
  constructor
  · rintro ⟨hp, hiso⟩
    ext x
    change ¬ IsOpen ({x} : Set X) ↔ x = p
    exact ⟨fun hx => by_contra fun hne => hx (hiso x hne), fun h => h ▸ hp⟩
  · intro h
    refine ⟨?_, fun x hne => by_contra fun hx_not_open => hne ?_⟩
    · have hp_mem : p ∈ ({p} : Set X) := rfl
      rw [← h] at hp_mem
      exact hp_mem
    · have hx_mem : x ∈ {y : X | ¬ IsOpen ({y} : Set X)} := hx_not_open
      rwa [h, Set.mem_singleton_iff] at hx_mem

section AuxLemmas

variable {X : Type u}

noncomputable def distTerm (φ : X → (ℕ → ℝ)) (p : X) (n : ℕ) (x : X) : ℝ :=
  ((1 : ℝ) / 2) ^ n * (|φ x n - φ p n| / (1 + |φ x n - φ p n|))

lemma distTerm_nonneg (φ : X → (ℕ → ℝ)) (p : X) (n : ℕ) (x : X) :
    0 ≤ distTerm φ p n x := by
  unfold distTerm
  positivity

lemma distTerm_le_geom (φ : X → (ℕ → ℝ)) (p : X) (n : ℕ) (x : X) :
    distTerm φ p n x ≤ ((1 : ℝ) / 2) ^ n := by
  unfold distTerm
  have hden : (0 : ℝ) < 1 + |φ x n - φ p n| := by positivity
  have hfrac : |φ x n - φ p n| / (1 + |φ x n - φ p n|) ≤ 1 := by
    rw [div_le_one hden]
    linarith [abs_nonneg (φ x n - φ p n)]
  calc
    ((1 : ℝ) / 2) ^ n * (|φ x n - φ p n| / (1 + |φ x n - φ p n|))
        ≤ ((1 : ℝ) / 2) ^ n * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = ((1 : ℝ) / 2) ^ n := mul_one _

lemma summable_distTerm (φ : X → (ℕ → ℝ)) (p : X) (x : X) :
    Summable (fun n => distTerm φ p n x) :=
  Summable.of_nonneg_of_le (fun n => distTerm_nonneg φ p n x)
    (fun n => distTerm_le_geom φ p n x) summable_geometric_two

noncomputable def sepFunc (φ : X → (ℕ → ℝ)) (p : X) (x : X) : ℝ :=
  ∑' n : ℕ, distTerm φ p n x

lemma continuous_sepFunc [TopologicalSpace X] {φ : X → (ℕ → ℝ)} (hφ : Continuous φ) (p : X) :
    Continuous (sepFunc φ p) := by
  refine continuous_tsum (fun n => ?_) summable_geometric_two (fun n x => ?_)
  · unfold distTerm
    have hcoord : Continuous (fun x : X => φ x n) := (continuous_apply n).comp hφ
    have hdiff : Continuous (fun x : X => |φ x n - φ p n|) :=
      (hcoord.sub continuous_const).abs
    exact continuous_const.mul <|
      hdiff.div (continuous_const.add hdiff) (fun x => by positivity)
  · rw [Real.norm_of_nonneg (distTerm_nonneg φ p n x)]
    exact distTerm_le_geom φ p n x

lemma sepFunc_self (φ : X → (ℕ → ℝ)) (p : X) : sepFunc φ p p = 0 := by
  simp [sepFunc, distTerm]

lemma sepFunc_nonneg (φ : X → (ℕ → ℝ)) (p : X) (x : X) : 0 ≤ sepFunc φ p x :=
  tsum_nonneg fun n => distTerm_nonneg φ p n x

lemma sepFunc_pos_of_ne {φ : X → (ℕ → ℝ)} (hinj : Function.Injective φ) {p x : X}
    (hne : x ≠ p) : 0 < sepFunc φ p x := by
  have hφne : φ x ≠ φ p := fun h => hne (hinj h)
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.mp hφne
  have hsub : φ x n₀ - φ p n₀ ≠ 0 := sub_ne_zero.mpr hn₀
  have habs : 0 < |φ x n₀ - φ p n₀| := abs_pos.mpr hsub
  have hpos : 0 < distTerm φ p n₀ x := by
    unfold distTerm
    positivity
  exact lt_of_lt_of_le hpos <|
    (summable_distTerm φ p x).le_tsum n₀ (fun j _ => distTerm_nonneg φ p j x)

end AuxLemmas

theorem basicallyDisconnected_iff_no_partition
    (X : Type u) [TopologicalSpace X] [T35Space X] (p : X)
    (hp : UniqueNonIsolatedPoint X p)
    (hiw : HasCountableInjectiveWeight X) :
    BasicallyDisconnected X ↔
      ¬ ∃ A B : Set X, Disjoint A B ∧ A ∪ B = Set.univ \ {p} ∧
        p ∈ closure A ∧ p ∈ closure B := by
  rcases hp with ⟨_hp_not_open, hp_iso⟩
  constructor
  · rintro hBD ⟨A, B, hDisj, hUnion, hpA, hpB⟩
    obtain ⟨φ, hφ_cont, hφ_inj⟩ := hiw
    have hp_not_A : p ∉ A := by
      intro hp_in_A
      have hp_in_U : p ∈ A ∪ B := Or.inl hp_in_A
      rw [hUnion] at hp_in_U
      exact hp_in_U.2 rfl
    classical
    let f₀ : X → ℝ := fun x => if x ∈ A then sepFunc φ p x else 0
    have hf₀_cont : Continuous f₀ := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxp : x = p
      · subst hxp
        have hf₀x : f₀ x = 0 := if_neg hp_not_A
        rw [ContinuousAt, hf₀x, Metric.nhds_basis_ball.tendsto_right_iff]
        intro ε hε
        have hd_tendsto : Filter.Tendsto (sepFunc φ x) (nhds x) (nhds 0) := by
          simpa [sepFunc_self φ x] using
            (continuous_sepFunc hφ_cont x).continuousAt (x := x) |>.tendsto
        have hball : {y : X | dist (sepFunc φ x y) 0 < ε} ∈ nhds x :=
          (Metric.nhds_basis_ball.tendsto_right_iff.mp hd_tendsto) ε hε
        refine Filter.mem_of_superset hball fun y hy => ?_
        change dist (sepFunc φ x y) 0 < ε at hy
        change dist (f₀ y) 0 < ε
        simp only [Real.dist_eq, sub_zero] at hy ⊢
        dsimp only [f₀]
        split_ifs
        · exact hy
        · simpa using hε
      · refine continuousAt_def.mpr fun V hV => ?_
        refine Filter.mem_of_superset ((hp_iso x hxp).mem_nhds rfl) fun y hy => ?_
        change f₀ y ∈ V
        rw [Set.mem_singleton_iff.mp hy]
        exact mem_of_mem_nhds hV
    have hcoz : {x : X | f₀ x ≠ 0} = A := by
      ext x
      change f₀ x ≠ 0 ↔ x ∈ A
      dsimp only [f₀]
      split_ifs with hxA
      · refine ⟨fun _ => hxA, fun _ => ?_⟩
        have hx_ne_p : x ≠ p := fun h => hp_not_A (h ▸ hxA)
        exact (sepFunc_pos_of_ne hφ_inj hx_ne_p).ne'
      · simp [hxA]
    have hOpenClA : IsOpen (closure A) := by
      simpa [hcoz] using hBD ⟨f₀, hf₀_cont⟩
    obtain ⟨b, hb_clA, hb_B⟩ := mem_closure_iff.mp hpB (closure A) hOpenClA hpA
    have hb_ne_p : b ≠ p := by
      intro hbp
      have hb_in_U : b ∈ A ∪ B := Or.inr hb_B
      rw [hUnion, hbp] at hb_in_U
      exact hb_in_U.2 rfl
    obtain ⟨y, hy_eq, hy_A⟩ := mem_closure_iff.mp hb_clA {b} (hp_iso b hb_ne_p) rfl
    rw [Set.mem_singleton_iff.mp hy_eq] at hy_A
    exact Set.disjoint_left.mp hDisj hy_A hb_B
  · intro hNoPart f
    let S : Set X := {x : X | f x ≠ 0}
    have hS_open : IsOpen S := isOpen_compl_singleton.preimage f.continuous
    rw [isOpen_iff_mem_nhds]
    intro x hx_cl
    by_cases hxp : x = p
    · subst hxp
      by_cases hfx : x ∈ S
      · exact Filter.mem_of_superset (hS_open.mem_nhds hfx) subset_closure
      · let B : Set X := (Set.univ \ {x}) \ S
        have hDisj : Disjoint S B :=
          Set.disjoint_left.mpr fun z hzS hzB => hzB.2 hzS
        have hSub : S ⊆ Set.univ \ {x} := fun z hzS =>
          ⟨trivial, fun hzx => hfx (hzx ▸ hzS)⟩
        have hUnion : S ∪ B = Set.univ \ {x} := Set.union_sdiff_cancel hSub
        have hx_not_clB : x ∉ closure B := fun hx_clB =>
          hNoPart ⟨S, B, hDisj, hUnion, hx_cl, hx_clB⟩
        refine Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hx_not_clB) ?_
        intro z hz_not_clB
        by_cases hzx : z = x
        · exact hzx ▸ hx_cl
        · by_cases hzS : z ∈ S
          · exact subset_closure hzS
          · exfalso
            exact hz_not_clB (subset_closure ⟨⟨trivial, hzx⟩, hzS⟩)
    · exact Filter.mem_of_superset ((hp_iso x hxp).mem_nhds rfl)
        (Set.singleton_subset_iff.mpr hx_cl)

end CriterePointUnique
