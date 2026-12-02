import OMAStatements.S_mo_296656

/-!
A one-point refinement of the real line. The identity map to the usual
line provides the injection. The positive and negative half-lines both
accumulate at zero because countably many deletions cannot empty an interval.

Based on the counterexample of Gemini (@Mythmaker28). The separation
argument and use of the Tietze extension theorem follow @xor2k, PR #173746.
-/

namespace OMA.RefinedLine
open Set Filter Topology OMA.S_mo_296656
universe u

def Line : Type u := ULift.{u} ℝ

private def point (r : ℝ) : Line.{u} := ULift.up r
private def coord (x : Line.{u}) : ℝ := ULift.down x

private lemma point_injective : Function.Injective (point : ℝ → Line.{u}) :=
  ULift.up_injective

/-- A neighborhood of zero contains an ordinary neighborhood except for a countable set.
All other points are isolated. -/
instance : TopologicalSpace Line.{u} where
  IsOpen U := point 0 ∈ U → point ⁻¹' U ∈ (𝓝 (0 : ℝ) ⊓ cocountable)
  isOpen_univ := fun _ => univ_mem
  isOpen_inter := fun _ _ hU hV hp => inter_mem (hU hp.1) (hV hp.2)
  isOpen_sUnion := by
    rintro S hS ⟨U, hU, hp⟩
    exact mem_of_superset (hS U hU hp) (preimage_mono (subset_sUnion_of_mem hU))

private lemma open_away {A : Set Line.{u}} (h : point 0 ∉ A) : IsOpen A :=
  fun hp => (h hp).elim

private lemma closed_countable {A : Set Line.{u}} (h : A.Countable) : IsClosed A := by
  apply isOpen_compl_iff.mp
  intro _
  apply mem_inf_of_right
  apply mem_cocountable.mpr
  simpa only [preimage_compl, compl_compl] using h.preimage point_injective

/-- At least one of two disjoint closed sets avoids zero and separates the pair. -/
instance : T4Space Line.{u} where
  t1 x := closed_countable (countable_singleton x)
  normal S T hS hT hST := by
    have separate (A B : Set Line.{u}) (hA : IsClosed A) (hp : point 0 ∉ A)
        (hd : Disjoint A B) : SeparatedNhds A B :=
      ⟨A, Aᶜ, open_away hp, hA.isOpen_compl, Subset.rfl,
        fun _ hb ha => Set.disjoint_left.mp hd ha hb, disjoint_compl_right⟩
    by_cases hp : point 0 ∈ S
    · exact (separate T S hT (fun ht => Set.disjoint_left.mp hST hp ht) hST.symm).symm
    · exact separate S T hS hp hST

private lemma bDiscrete_line : BDiscrete Line.{u} := by
  intro A hA
  have hc := closed_countable hA
  refine ⟨hc, fun g => ?_⟩
  obtain ⟨G, -, hG⟩ := g.exists_norm_eq_domRestrict_eq_of_closed hc
  exact ⟨G, fun a => DFunLike.congr_fun hG a⟩

private lemma continuous_coord : Continuous (coord : Line.{u} → ℝ) := by
  rw [continuous_def]
  exact fun U hU hp => mem_inf_of_left (hU.mem_nhds hp)

private lemma weight_line : HasCountableInjectiveWeight Line.{u} := by
  refine ⟨fun x _ => coord x, continuous_pi fun _ => continuous_coord, ?_⟩
  intro x y h
  exact ULift.down_injective (congrFun h 0)

/-- Every neighborhood of zero meets both open half-lines. -/
private lemma both_sides {U : Set Line.{u}} (hU : IsOpen U) (hp : point 0 ∈ U) :
    (∃ x : ℝ, 0 < x ∧ point x ∈ U) ∧ (∃ x : ℝ, x < 0 ∧ point x ∈ U) := by
  obtain ⟨S, hS, T, hT, hST⟩ := mem_inf_iff_superset.mp (hU hp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
  have hit {a b : ℝ} (hab : a < b) (lo : -ε ≤ a) (hi : b ≤ ε) :
      ∃ x ∈ Ioo a b, point x ∈ U := by
    by_contra! miss
    apply hab.not_ge
    apply Cardinal.Real.Ioo_countable_iff.mp
    refine (mem_cocountable.mp hT).mono ?_
    intro x hx hxT
    have hxS : x ∈ S := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lo.trans_lt hx.1, hx.2.trans_le hi⟩)
    exact miss x hx (hST ⟨hxS, hxT⟩)
  obtain ⟨r, hr, hrU⟩ := hit hε (by linarith) le_rfl
  obtain ⟨s, hs, hsU⟩ := hit (neg_lt_zero.mpr hε) le_rfl (by linarith)
  exact ⟨⟨r, hr.1, hrU⟩, s, hs.2, hsU⟩

private lemma not_basic : ¬ BasicallyDisconnected Line.{u} := by
  let f : C(Line.{u}, ℝ) := ⟨fun x => max (coord x) 0, continuous_coord.max continuous_const⟩
  let A := {x : Line.{u} | f x ≠ 0}
  have hp : point 0 ∈ closure A := by
    apply mem_closure_iff.mpr
    intro U hU hpU
    obtain ⟨r, hr, hrU⟩ := (both_sides hU hpU).1
    exact ⟨point r, hrU, by
      change max r 0 ≠ 0
      simpa only [max_eq_left hr.le] using hr.ne'⟩
  intro h
  obtain ⟨s, hs, hsA⟩ := (both_sides (h f) hp).2
  have ho : IsOpen ({point s} : Set Line.{u}) :=
    open_away fun he => hs.ne' (point_injective (mem_singleton_iff.mp he))
  obtain ⟨y, hy, hA⟩ := mem_closure_iff.mp hsA {point s} ho rfl
  rw [mem_singleton_iff.mp hy] at hA
  exact hA (max_eq_right hs.le)

end OMA.RefinedLine

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296656.main) := by
  intro h
  open OMA.RefinedLine in
  exact not_basic (h Line bDiscrete_line weight_line)
