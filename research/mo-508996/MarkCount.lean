import OMAStatements.S_mo_508996

/-! Two exact counting criteria for MathOverflow 508996.
The first counts triples by their generated subgroup. The second connects the
kernel's definition of rigidity with the count of generating triples. -/

namespace MarkCount508996

open OMA.S_mo_508996

variable {G : Type} [Group G]

abbrev Pieces (C : Fin 3 → Set G) (K : Subgroup G) :=
  {t : Fin 3 → G // (∀ i, t i ∈ C i) ∧ Subgroup.closure (Set.range t) = K}

def InSubgroup (C : Fin 3 → Set G) (H : Subgroup G) :=
  (i : Fin 3) → {x : G // x ∈ C i ∧ x ∈ H}

/-- Class-prescribed triples inside H partition by the subgroup they generate. -/
def splitBySubgroup (C : Fin 3 → Set G) (H : Subgroup G) :
    InSubgroup C H ≃ (K : {K : Subgroup G // K ≤ H}) × Pieces C K.val where
  toFun t :=
    let u : Fin 3 → G := fun i => (t i).val
    let K := Subgroup.closure (Set.range u)
    have within : K ≤ H := by
      change Subgroup.closure (Set.range u) ≤ H
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (t i).property.2
    ⟨⟨K, within⟩, ⟨u, fun i => (t i).property.1, rfl⟩⟩
  invFun p := fun i =>
    ⟨p.2.val i, p.2.property.1 i, p.1.property (by
      exact (le_of_eq p.2.property.2) (Subgroup.subset_closure ⟨i, rfl⟩))⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨K, hK⟩, ⟨u, hc, he⟩⟩
    change Subgroup.closure (Set.range u) = K at he
    subst K
    rfl

/-- Exact recurrence on actual subgroups, including arbitrary repeated classes. -/
theorem count_by_generated_subgroup [Finite G] (C : Fin 3 → Set G) (H : Subgroup G)
    [Fintype {K : Subgroup G // K ≤ H}] :
    (∏ i, Nat.card {x : G // x ∈ C i ∧ x ∈ H}) =
      ∑ K : {K : Subgroup G // K ≤ H}, Nat.card (Pieces C K.val) := by
  classical
  let := Fintype.ofFinite G
  simpa [InSubgroup, Nat.card_pi, Nat.card_sigma] using Nat.card_congr (splitBySubgroup C H)

abbrev Profile (t : Fin 3 → G) := {s : Fin 3 → G // Generates s ∧ ∀ i, IsConj (t i) (s i)}

def conjugateTriple (t : Fin 3 → G) (ht : Generates t) (g : G) : Profile t := by
  refine ⟨(MulAut.conj g) ∘ t, ?_, fun i => isConj_iff.mpr ⟨g, rfl⟩⟩
  change Subgroup.closure (Set.range ((MulAut.conj g).toMonoidHom ∘ t)) = ⊤
  rw [Set.range_comp, ← MonoidHom.map_closure, ht,
      Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective]

/-- This is the official rigidity predicate restricted to a centerless finite group. -/
theorem rigid_iff_profile_card [Finite G] (t : Fin 3 → G) (ht : Generates t)
    (hz : Function.Injective (MulAut.conj : G →* MulAut G)) :
    IsRigid t ↔ Nat.card (Profile t) = Nat.card G := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Profile t)
  have hinj : Function.Injective (conjugateTriple t ht) := by
    intro a b hab
    apply hz
    have eqhom : (MulAut.conj a).toMonoidHom = (MulAut.conj b).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense ht
      rintro _ ⟨i,rfl⟩
      exact congrFun (congrArg Subtype.val hab) i
    ext v
    exact DFunLike.congr_fun eqhom v
  have hsurj : IsRigid t ↔ Function.Surjective (conjugateTriple t ht) := by
    constructor
    · intro h s
      obtain ⟨g, hg⟩ := h s.val s.property.1 s.property.2
      exact ⟨g, Subtype.ext (funext fun i => (hg i).symm)⟩
    · intro h s hs hc
      obtain ⟨g, hg⟩ := h ⟨s, hs, hc⟩
      exact ⟨g, fun i => (congrFun (congrArg Subtype.val hg) i).symm⟩
  rw [hsurj, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact ⟨fun hs => (Fintype.card_of_bijective ⟨hinj,hs⟩).symm, fun h =>
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,h.symm⟩).2⟩

#print axioms count_by_generated_subgroup
#print axioms rigid_iff_profile_card
end MarkCount508996
