import OMAStatements.S_mo_296656

-- Problem: Is every b-discrete space X with countable injective weight basically disconnected?
-- Upstream: statements/mo-296656.lean (declaration OMA.S_mo_296656.main)
-- Credit: @Mythmaker28
-- Disproof by explicit ZFC counterexample: a countable family of uncountable stalks glued at infinity.

namespace OMA.Disproof_mo_296656

universe u

open scoped BoundedContinuousFunction
open OMA.S_mo_296656

abbrev Pt : Type u := Option (ℕ × ULift.{u} ℝ)

instance instTopPt : TopologicalSpace Pt.{u} where
  IsOpen U :=
    (none : Pt.{u}) ∈ U →
      ∃ N : ℕ, ∀ n ≥ N, {r : ℝ | (some (n, ULift.up r) : Pt.{u}) ∉ U}.Countable
  isOpen_univ := fun _ => ⟨0, fun _ _ => by simp⟩
  isOpen_inter := by
    intro U V hU hV ⟨hUn, hVn⟩
    obtain ⟨N₁, hN₁⟩ := hU hUn
    obtain ⟨N₂, hN₂⟩ := hV hVn
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hc₁ := hN₁ n ((le_max_left _ _).trans hn)
    have hc₂ := hN₂ n ((le_max_right _ _).trans hn)
    refine (hc₁.union hc₂).mono ?_
    intro r hr
    change (some (n, ULift.up r) : Pt.{u}) ∉ U ∩ V at hr
    rw [Set.mem_inter_iff, not_and_or] at hr
    exact hr
  isOpen_sUnion := by
    intro S hS ⟨U₀, hU₀S, hnone⟩
    obtain ⟨N, hN⟩ := hS U₀ hU₀S hnone
    refine ⟨N, fun n hn => (hN n hn).mono ?_⟩
    intro r hr hrU₀
    exact hr ⟨U₀, hU₀S, hrU₀⟩

lemma isOpen_iff_pt {U : Set Pt.{u}} :
    IsOpen U ↔
      ((none : Pt.{u}) ∈ U →
        ∃ N : ℕ, ∀ n ≥ N, {r : ℝ | (some (n, ULift.up r) : Pt.{u}) ∉ U}.Countable) :=
  Iff.rfl

lemma isOpen_of_notMem_none {U : Set Pt.{u}} (h : (none : Pt.{u}) ∉ U) : IsOpen U :=
  isOpen_iff_pt.mpr fun h' => (h h').elim

lemma isOpen_singleton_some (p : ℕ × ULift.{u} ℝ) : IsOpen ({some p} : Set Pt.{u}) :=
  isOpen_of_notMem_none (by simp)

lemma isClosed_singleton_some (p : ℕ × ULift.{u} ℝ) : IsClosed ({some p} : Set Pt.{u}) := by
  rw [← isOpen_compl_iff, isOpen_iff_pt]
  intro _
  refine ⟨p.1 + 1, fun n hn => Set.countable_empty.mono ?_⟩
  intro r hr
  change (some (n, ULift.up r) : Pt.{u}) ∉ ({some p} : Set Pt.{u})ᶜ at hr
  rw [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hr
  injection hr with hp
  have hn_eq : n = p.1 := congrArg Prod.fst hp
  omega

lemma isClopen_singleton_some (p : ℕ × ULift.{u} ℝ) : IsClopen ({some p} : Set Pt.{u}) :=
  ⟨isClosed_singleton_some p, isOpen_singleton_some p⟩

lemma isClopen_of_mem_none {U : Set Pt.{u}} (hU : IsOpen U) (h : (none : Pt.{u}) ∈ U) :
    IsClopen U :=
  ⟨isOpen_compl_iff.mp (isOpen_of_notMem_none (by simp [h])), hU⟩

lemma isOpen_tail (N : ℕ) : IsOpen ({x : Pt.{u} | ∀ n r, x = some (n, r) → N ≤ n}) := by
  rw [isOpen_iff_pt]
  intro _
  refine ⟨N, fun n hn => Set.countable_empty.mono ?_⟩
  intro r hr
  exfalso
  apply hr
  intro m s hms
  injection hms with hms'
  injection hms' with hm _
  omega

lemma continuousAt_of_const_on_open {Y : Type*} [TopologicalSpace Y] {f : Pt.{u} → Y}
    {x : Pt.{u}} {W : Set Pt.{u}} (hW : IsOpen W) (hx : x ∈ W) (hc : ∀ y ∈ W, f y = f x) :
    ContinuousAt f x :=
  continuousAt_def.mpr fun V hV =>
    Filter.mem_of_superset (hW.mem_nhds hx) fun y hy => by
      change f y ∈ V
      rw [hc y hy]
      exact mem_of_mem_nhds hV

lemma continuousAt_some {Y : Type*} [TopologicalSpace Y] (f : Pt.{u} → Y)
    (p : ℕ × ULift.{u} ℝ) : ContinuousAt f (some p) :=
  continuousAt_of_const_on_open (isOpen_singleton_some p) rfl fun _ hy => by
    rw [Set.mem_singleton_iff.mp hy]

instance instT0Pt : T0Space Pt.{u} := by
  rw [t0Space_iff_inseparable]
  intro x y h
  by_contra hne
  cases x with
  | none =>
    cases y with
    | none => exact hne rfl
    | some q =>
      have hmem := (inseparable_iff_forall_isOpen.mp h {some q} (isOpen_singleton_some q)).mpr rfl
      simp at hmem
  | some p =>
    have hmem := (inseparable_iff_forall_isOpen.mp h {some p} (isOpen_singleton_some p)).mp rfl
    exact hne hmem.symm

instance instCompletelyRegularPt : CompletelyRegularSpace Pt.{u} :=
  CompletelyRegularSpace.of_isTopologicalBasis_clopens <|
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.2) fun x U hxU hU =>
      match x with
      | none => ⟨U, isClopen_of_mem_none hU hxU, hxU, Set.Subset.rfl⟩
      | some p => ⟨{some p}, isClopen_singleton_some p, rfl, Set.singleton_subset_iff.mpr hxU⟩

instance instT35Pt : T35Space Pt.{u} := {}

lemma isOpen_compl_of_countable {C : Set Pt.{u}} (hC : C.Countable) : IsOpen Cᶜ := by
  rw [isOpen_iff_pt]
  intro _
  refine ⟨0, fun n _ => ?_⟩
  have hinj : Function.Injective (fun r : ℝ => (some (n, ULift.up r) : Pt.{u})) := by
    intro r₁ r₂ h
    injection h with h'
    injection h' with _ hr
    exact ULift.up.inj hr
  refine (hC.preimage hinj).mono ?_
  intro r hr
  change (some (n, ULift.up r) : Pt.{u}) ∉ Cᶜ at hr
  rw [Set.mem_compl_iff, not_not] at hr
  exact hr

lemma bDiscrete_pt : BDiscrete Pt.{u} := by
  intro A hA
  refine ⟨isOpen_compl_iff.mp (isOpen_compl_of_countable hA), ?_⟩
  intro g
  classical
  by_cases hn : (none : Pt.{u}) ∈ A
  · let A' : Set Pt.{u} := A \ {none}
    have hA' : A'.Countable := hA.mono Set.sdiff_subset
    have hn' : (none : Pt.{u}) ∉ A' := fun h => h.2 rfl
    let G₀ : Pt.{u} → ℝ := fun x => if hx : x ∈ A' then g ⟨x, hx.1⟩ else g ⟨none, hn⟩
    have hcont : Continuous G₀ := by
      rw [continuous_iff_continuousAt]
      intro x
      cases x with
      | some p => exact continuousAt_some G₀ p
      | none =>
        refine continuousAt_of_const_on_open (isOpen_compl_of_countable hA') hn' ?_
        intro y hy
        have hy' : y ∉ A' := hy
        simp [G₀, hy', hn']
    have hbound : ∀ x, ‖G₀ x‖ ≤ ‖g‖ := by
      intro x
      dsimp only [G₀]
      split_ifs with hx <;> exact BoundedContinuousFunction.norm_coe_le_norm g _
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup G₀ hcont ‖g‖ hbound, ?_⟩
    intro ⟨x, hx⟩
    change G₀ x = g ⟨x, hx⟩
    dsimp only [G₀]
    split_ifs with hx'
    · rfl
    · have hxn : x = none := by
        by_contra hne
        exact hx' ⟨hx, hne⟩
      subst hxn
      rfl
  · let G₀ : Pt.{u} → ℝ := fun x => if hx : x ∈ A then g ⟨x, hx⟩ else 0
    have hcont : Continuous G₀ := by
      rw [continuous_iff_continuousAt]
      intro x
      cases x with
      | some p => exact continuousAt_some G₀ p
      | none =>
        refine continuousAt_of_const_on_open (isOpen_compl_of_countable hA) hn ?_
        intro y hy
        have hy' : y ∉ A := hy
        simp [G₀, hy', hn]
    have hbound : ∀ x, ‖G₀ x‖ ≤ ‖g‖ := by
      intro x
      dsimp only [G₀]
      split_ifs with hx
      · exact BoundedContinuousFunction.norm_coe_le_norm g _
      · simp
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup G₀ hcont ‖g‖ hbound, ?_⟩
    intro ⟨x, hx⟩
    change G₀ x = g ⟨x, hx⟩
    simp [G₀, hx]

lemma continuous_of_bound_inv {g : Pt.{u} → ℝ} (hnone : g none = 0)
    (hb : ∀ n r, |g (some (n, r))| ≤ 1 / ((n : ℝ) + 1)) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | some p => exact continuousAt_some g p
  | none =>
    rw [ContinuousAt, hnone, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.mem_of_superset ((isOpen_tail N).mem_nhds (by simp)) ?_
    intro y hy
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    cases y with
    | none => simpa [hnone] using hε
    | some p =>
      have hpN : N ≤ p.1 := hy p.1 p.2 rfl
      have hle : 1 / ((p.1 : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hpN 1
      exact (hb p.1 p.2).trans_lt (hle.trans_lt hN)

noncomputable def squash (r : ℝ) : ℝ := r / (1 + |r|)

lemma abs_squash_le_one (r : ℝ) : |squash r| ≤ 1 := by
  unfold squash
  have hpos : (0 : ℝ) < 1 + |r| := by linarith [abs_nonneg r]
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  linarith [abs_nonneg r]

lemma squash_injective : Function.Injective squash := by
  intro r₁ r₂ h
  unfold squash at h
  have hp₁ : (1 + |r₁| : ℝ) ≠ 0 := by linarith [abs_nonneg r₁]
  have hp₂ : (1 + |r₂| : ℝ) ≠ 0 := by linarith [abs_nonneg r₂]
  rw [div_eq_div_iff hp₁ hp₂] at h
  rcases le_total 0 r₁ with hr₁ | hr₁ <;> rcases le_total 0 r₂ with hr₂ | hr₂ <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] at h <;> nlinarith

noncomputable def phi : Pt.{u} → (ℕ → ℝ)
  | none => fun _ => 0
  | some (n, r) => fun k =>
      if k = 0 then 1 / ((n : ℝ) + 1)
      else if k = 1 then squash r.down / ((n : ℝ) + 1)
      else 0

lemma hasCountableInjectiveWeight_pt : HasCountableInjectiveWeight Pt.{u} := by
  refine ⟨phi, ?_, ?_⟩
  · rw [continuous_pi_iff]
    intro k
    match k with
    | 0 =>
      refine continuous_of_bound_inv rfl fun n r => ?_
      simp only [phi, ↓reduceIte]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [abs_of_pos hpos]
    | 1 =>
      refine continuous_of_bound_inv rfl fun n r => ?_
      simp only [phi, one_ne_zero, ↓reduceIte]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hpos]
      simpa [one_div] using div_le_div_of_nonneg_right (abs_squash_le_one r.down) hpos.le
    | k + 2 =>
      have hzero : (fun x : Pt.{u} => phi x (k + 2)) = fun _ => 0 := by
        ext x
        cases x <;> simp [phi]
      rw [hzero]
      exact continuous_const
  · intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some q =>
        have h0 := congr_fun hxy 0
        simp only [phi, ↓reduceIte] at h0
        linarith [show (0 : ℝ) < 1 / ((q.1 : ℝ) + 1) by positivity]
    | some p =>
      cases y with
      | none =>
        have h0 := congr_fun hxy 0
        simp only [phi, ↓reduceIte] at h0
        linarith [show (0 : ℝ) < 1 / ((p.1 : ℝ) + 1) by positivity]
      | some q =>
        rcases p with ⟨n₁, r₁⟩
        rcases q with ⟨n₂, r₂⟩
        have h0 := congr_fun hxy 0
        simp only [phi, ↓reduceIte] at h0
        have hn_real : (n₁ : ℝ) + 1 = (n₂ : ℝ) + 1 := by
          have hp1 : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
          have hp2 : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
          rw [div_eq_div_iff hp1.ne' hp2.ne'] at h0
          linarith
        have hn : n₁ = n₂ := by exact_mod_cast add_right_cancel hn_real
        subst hn
        have h1 := congr_fun hxy 1
        simp only [phi, one_ne_zero, ↓reduceIte] at h1
        have hp1 : ((n₁ : ℝ) + 1) ≠ 0 := by positivity
        have hsq : squash r₁.down = squash r₂.down := (div_left_inj' hp1).mp h1
        have hr : r₁ = r₂ := ULift.ext _ _ (squash_injective hsq)
        subst hr
        rfl

noncomputable def testVal : Pt.{u} → ℝ
  | none => 0
  | some (n, _) => if n % 2 = 0 then 1 / ((n : ℝ) + 1) else 0

lemma continuous_testVal : Continuous (testVal : Pt.{u} → ℝ) := by
  refine continuous_of_bound_inv rfl fun n r => ?_
  dsimp only [testVal]
  split_ifs
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [abs_of_pos hpos]
  · rw [abs_zero]
    positivity

lemma not_basicallyDisconnected_pt : ¬ BasicallyDisconnected Pt.{u} := by
  intro hbd
  let f : C(Pt.{u}, ℝ) := ⟨testVal.{u}, continuous_testVal.{u}⟩
  have hopen : IsOpen (closure {x : Pt.{u} | f x ≠ 0}) := hbd f
  have hnone_mem : (none : Pt.{u}) ∈ closure {x : Pt.{u} | f x ≠ 0} := by
    rw [mem_closure_iff]
    intro U hU hnoneU
    obtain ⟨N, hN⟩ := isOpen_iff_pt.mp hU hnoneU
    have hcount := hN (2 * N) (by omega)
    have hex : ∃ r : ℝ, (some (2 * N, ULift.up r) : Pt.{u}) ∈ U := by
      by_contra hall
      apply Cardinal.not_countable_real
      exact hcount.mono fun r _ hrU => hall ⟨r, hrU⟩
    obtain ⟨r, hrU⟩ := hex
    refine ⟨some (2 * N, ULift.up r), hrU, ?_⟩
    change testVal.{u} (some (2 * N, ULift.up r)) ≠ 0
    have hev : (2 * N) % 2 = 0 := by omega
    simp only [testVal, hev, ↓reduceIte]
    positivity
  obtain ⟨M, hM⟩ := isOpen_iff_pt.mp hopen hnone_mem
  have hodd_count := hM (2 * M + 1) (by omega)
  apply Cardinal.not_countable_real
  refine hodd_count.mono ?_
  intro r _ hr_cl
  rw [mem_closure_iff] at hr_cl
  obtain ⟨y, hy_sing, hy_nz⟩ :=
    hr_cl {some (2 * M + 1, ULift.up r)} (isOpen_singleton_some _) rfl
  rw [Set.mem_singleton_iff.mp hy_sing] at hy_nz
  change testVal.{u} (some (2 * M + 1, ULift.up r)) ≠ 0 at hy_nz
  simp [testVal] at hy_nz

end OMA.Disproof_mo_296656

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296656.main) := by
  intro h
  exact OMA.Disproof_mo_296656.not_basicallyDisconnected_pt
    (h OMA.Disproof_mo_296656.Pt
      OMA.Disproof_mo_296656.bDiscrete_pt
      OMA.Disproof_mo_296656.hasCountableInjectiveWeight_pt)
