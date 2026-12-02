import OMAStatements.S_mo_508996
/-! The product of the three full involution classes always includes a
nongenerating tuple in a nonabelian finite simple group. -/
open OMA.S_mo_508996
open scoped Pointwise
namespace CommonSylow508996

variable {G : Type} [Group G] [Finite G]

theorem realise_in_sylow (x : G) (hx : orderOf x = 2) (P : Sylow 2 G) :
    ∃ y : G, IsConj x y ∧ y ∈ P := by
  have hp : IsPGroup 2 (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := 1) (by simpa using (Nat.card_zpowers x).trans hx)
  obtain ⟨Q,hQ⟩ := hp.exists_le_sylow
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G Q P
  refine ⟨g*x*g⁻¹, isConj_iff.mpr ⟨g,rfl⟩, ?_⟩
  rw [← hg]
  change g*x*g⁻¹ ∈ (MulAut.conj g • (Q : Subgroup G) : Subgroup G)
  exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) Q (hQ (Subgroup.mem_zpowers x))

theorem nongenerating_same_classes [IsSimpleGroup G] (hab : ∃ a b : G, a*b ≠ b*a)
    (t : Fin 3 → G) (hi : ∀ i, orderOf (t i) = 2) :
    ∃ s : Fin 3 → G, (∀ i, IsConj (t i) (s i)) ∧ ¬ Generates s := by
  classical
  let P : Sylow 2 G := Classical.choice inferInstance
  choose s hs hmem using fun i => realise_in_sylow (t i) (hi i) P
  refine ⟨s,hs,?_⟩
  intro hgen
  have hle : Subgroup.closure (Set.range s) ≤ (P : Subgroup G) := by
    rw [Subgroup.closure_le]
    exact Set.forall_mem_range.mpr hmem
  change Subgroup.closure (Set.range s) = ⊤ at hgen
  have htop : (P : Subgroup G) = ⊤ := top_unique (hgen ▸ hle)
  have hp : IsPGroup 2 G := P.isPGroup'.of_equiv ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)
  have hc := hp.bot_lt_center
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with h | h
  · exact hc.ne h.symm
  · obtain ⟨a,b,hn⟩ := hab
    have hm : b ∈ Subgroup.center G := h ▸ Subgroup.mem_top _
    exact hn (Subgroup.mem_center_iff.mp hm a)

abbrev FullProfile (t : Fin 3 → G) :=
  {s : Fin 3 → G // ∀ i, IsConj (t i) (s i)}

abbrev GeneratingProfile (t : Fin 3 → G) :=
  {s : Fin 3 → G // Generates s ∧ ∀ i, IsConj (t i) (s i)}

/-- Counting the entire Cartesian product of the classes always overcounts
the generating triples in a nonabelian finite simple group. -/
theorem generating_count_strictly_smaller [IsSimpleGroup G]
    (hab : ∃ a b : G, a*b ≠ b*a) (t : Fin 3 → G) (hi : ∀ i, orderOf (t i) = 2) :
    Nat.card (GeneratingProfile t) < Nat.card (FullProfile t) := by
  classical
  let forget : GeneratingProfile t → FullProfile t := fun u => ⟨u.val, u.property.2⟩
  have hinj : Function.Injective forget := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun w : FullProfile t => w.val) h
  obtain ⟨s, same, nongenerating⟩ := nongenerating_same_classes hab t hi
  have missed : ¬ Function.Surjective forget := by
    intro onto
    obtain ⟨u, eq⟩ := onto ⟨s, same⟩
    have heq : u.val = s := congrArg Subtype.val eq
    exact nongenerating (heq ▸ u.property.1)
  let := Fintype.ofFinite (GeneratingProfile t)
  let := Fintype.ofFinite (FullProfile t)
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_not_surjective forget hinj missed

#print axioms generating_count_strictly_smaller
#print axioms realise_in_sylow
#print axioms nongenerating_same_classes
end CommonSylow508996
