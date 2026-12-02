import OMAStatements.S_mo_508996
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

-- Credit: @Mythmaker28

/-! An integer-weight certificate for a positive answer to MO-508996.
H1 asks only for subgroup incidence data and intersections with three
involution classes. H2 is the exact subgroup-counting identity for all finite
groups, including ordered triples with repeated classes. -/
namespace OMA.R_mo_508996_R1
open scoped BigOperators Classical
open OMA.S_mo_508996

private theorem isolateTop {G : Type} [Group G] [Fintype (Subgroup G)]
    (w c : Subgroup G → ℤ)
    (hw : ∀ K : Subgroup G, (∑ H : Subgroup G, if K ≤ H then w H else 0) =
       if K = ⊤ then 1 else 0) :
    (∑ H : Subgroup G, w H * ∑ K : Subgroup G, if K ≤ H then c K else 0) = c ⊤ := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ K : Subgroup G, (∑ H : Subgroup G, if K ≤ H then w H else 0) * c K := by
      apply Finset.sum_congr rfl
      intro K _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro H _
      by_cases h : K ≤ H <;> simp [h]
    _ = _ := by simp_rw [hw]; simp

private theorem orbitRigid {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hna : ∃ a b : G, a*b ≠ b*a) (s : Fin 3 → G) (hs : Generates s)
    (he : Nat.card {v : Fin 3 → G // Generates v ∧ ∀ i, IsConj (s i) (v i)} = Nat.card G) :
    IsRigid s := by
  classical
  have hc : Function.Injective (MulAut.conj : G →* MulAut G) := by
    apply MulAut.conj.ker_eq_bot_iff.mp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MulAut.conj : G →* MulAut G).ker inferInstance with h | h
    · exact h
    · obtain ⟨a,b,hab⟩ := hna
      have ha : a ∈ MulAut.conj.ker := h ▸ Subgroup.mem_top a
      have ht : (MulAut.conj a) b = b := DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) b
      change a*b*a⁻¹=b at ht
      exact (hab (mul_inv_eq_iff_eq_mul.mp ht)).elim
  let P := {v : Fin 3 → G // Generates v ∧ ∀ i, IsConj (s i) (v i)}
  let f (g : G) : P := by
    refine ⟨(MulAut.conj g) ∘ s, ?_, fun i => isConj_iff.mpr ⟨g,rfl⟩⟩
    change Subgroup.closure (Set.range ((MulAut.conj g).toMonoidHom ∘ s)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, hs,
        Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective]
  have hf : Function.Injective f := by
    intro a b hab
    apply hc
    have eqhom : (MulAut.conj a).toMonoidHom = (MulAut.conj b).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hs
      rintro _ ⟨i,rfl⟩
      exact congrFun (congrArg Subtype.val hab) i
    ext v
    exact DFunLike.congr_fun eqhom v
  let : Fintype P := Fintype.ofFinite _
  have hcard : Fintype.card P = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using (show Nat.card P = Nat.card G from he)
  have honto := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard.symm⟩).2
  intro v hv hvclass
  obtain ⟨g, hg⟩ := honto ⟨v, hv, hvclass⟩
  exact ⟨g, fun i => (congrFun (congrArg Subtype.val hg) i).symm⟩

/-- The dual incidence equations define the top-subgroup Möbius weights.
The last equality is a finite arithmetic test involving only class intersections. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Fintype (Subgroup G)),
    IsSimpleGroup G ∧ (∃ a b : G, a*b ≠ b*a) ∧
    ∃ (t : Fin 3 → G) (w : Subgroup G → ℤ), (∀ i, orderOf (t i) = 2) ∧
      (∀ K : Subgroup G, (∑ H : Subgroup G, if K ≤ H then w H else 0) =
        if K = ⊤ then 1 else 0) ∧
      (∑ H : Subgroup G, w H * ∏ i : Fin 3,
        (Nat.card {x : G // IsConj (t i) x ∧ x ∈ H} : ℤ)) = Nat.card G

/-- Count triples lying in a subgroup by their exact generated subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Fintype (Subgroup G)]
    (C : Fin 3 → Set G) (H : Subgroup G),
    (∏ i : Fin 3, (Nat.card {x : G // x ∈ C i ∧ x ∈ H} : ℤ)) =
    ∑ K : Subgroup G, if K ≤ H then
      (Nat.card {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K} : ℤ)
      else 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_508996.main := by
  classical
  rintro ⟨G, gr, fg, fs, sim, hna, t, w, ht, hw, hnum⟩ count
  let C (i : Fin 3) := {x : G | IsConj (t i) x}
  let E (K : Subgroup G) := {v : Fin 3 → G // (∀ i, v i ∈ C i) ∧ Subgroup.closure (Set.range v) = K}
  have hn : (Nat.card (E ⊤) : ℤ) = Nat.card G := by
    convert hnum using 1
    symm
    calc
      _ = ∑ H : Subgroup G, w H * ∑ K : Subgroup G,
            if K ≤ H then (Nat.card (E K) : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro H _
        rw [← count G C H]
        rfl
      _ = _ := isolateTop w (fun K => (Nat.card (E K) : ℤ)) hw
  have he : Nat.card (E ⊤) = Nat.card G := by exact_mod_cast hn
  have hpos : 0 < Nat.card (E ⊤) := he ▸ Nat.card_pos
  obtain ⟨⟨s, hsc, hsg⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  refine ⟨G,gr,inferInstance,sim,hna,s,fun i => ?_, hsg, ?_⟩
  · obtain ⟨g,hg⟩ := hsc i
    exact (SemiconjBy.orderOf_eq (g : G) hg).symm.trans (ht i)
  · apply orbitRigid hna s hsg
    let equiv : {v : Fin 3 → G // Generates v ∧ ∀ i, IsConj (s i) (v i)} ≃ E ⊤ :=
      Equiv.subtypeEquivRight fun v => by
        constructor
        · rintro ⟨hg,hc⟩
          exact ⟨fun i => (hsc i).trans (hc i),hg⟩
        · rintro ⟨hc,hg⟩
          exact ⟨hg, fun i => (hsc i).symm.trans (hc i)⟩
    exact (Nat.card_congr equiv).trans he

end OMA.R_mo_508996_R1

namespace MarkCount508996
open OMA.S_mo_508996
variable {G : Type} [Group G]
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

end MarkCount508996

namespace MO508996
open scoped BigOperators Classical
private theorem isolateTopSupplement {G : Type} [Group G] [Fintype (Subgroup G)]
    (w c : Subgroup G → ℤ)
    (hw : ∀ K : Subgroup G, (∑ H : Subgroup G, if K ≤ H then w H else 0) =
       if K = ⊤ then 1 else 0) :
    (∑ H : Subgroup G, w H * ∑ K : Subgroup G, if K ≤ H then c K else 0) = c ⊤ := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ K : Subgroup G, (∑ H : Subgroup G, if K ≤ H then w H else 0) * c K := by
      apply Finset.sum_congr rfl
      intro K _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro H _
      by_cases h : K ≤ H <;> simp [h]
    _ = _ := by simp_rw [hw]; simp



/-- The incidence constraint in the arithmetic reduction is solvable for
every finite subgroup lattice, independently of the three involution classes. -/
theorem exists_top_weights (G : Type) [Group G] [Fintype (Subgroup G)] :
    ∃ w : Subgroup G → ℤ, ∀ K : Subgroup G,
      (∑ H : Subgroup G, if K ≤ H then w H else 0) =
        if K = ⊤ then 1 else 0 := by
  classical
  let : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  refine ⟨fun H => IncidenceAlgebra.mu ℤ H ⊤, fun K => ?_⟩
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun H : Subgroup G => K ≤ H) = Finset.Icc K ⊤ := by
    ext H
    simp
  rw [hset]
  exact IncidenceAlgebra.sum_Icc_mu_left K ⊤


private theorem measure_count : OMA.R_mo_508996_R1.H2 := by
  classical
  intro G gr fg fs C H
  let InH := (i : Fin 3) → {x : G // x ∈ C i ∧ x ∈ H}
  let Exact (K : Subgroup G) := {t : Fin 3 → G //
    (∀ i, t i ∈ C i) ∧ Subgroup.closure (Set.range t) = K}
  let split : InH ≃ ((K : {K : Subgroup G // K ≤ H}) × Exact K.val) :=
    { toFun := fun t =>
        let u : Fin 3 → G := fun i => (t i).val
        let K := Subgroup.closure (Set.range u)
        have within : K ≤ H := by
          change Subgroup.closure (Set.range u) ≤ H
          rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact (t i).property.2
        ⟨⟨K, within⟩, ⟨u, fun i => (t i).property.1, rfl⟩⟩
      invFun := fun p i =>
        ⟨p.2.val i, p.2.property.1 i, p.1.property (by
          exact (le_of_eq p.2.property.2) (Subgroup.subset_closure ⟨i, rfl⟩))⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨K, hK⟩, ⟨u, hc, he⟩⟩
        change Subgroup.closure (Set.range u) = K at he
        subst K
        rfl }
  have counted : (∏ i : Fin 3, Nat.card {x : G // x ∈ C i ∧ x ∈ H}) =
      ∑ K : {K : Subgroup G // K ≤ H}, Nat.card (Exact K.val) := by
    simpa only [InH, Nat.card_pi, Nat.card_sigma] using Nat.card_congr split
  have reindex : (∑ K : {K : Subgroup G // K ≤ H}, Nat.card (Exact K.val)) =
      ∑ K : Subgroup G, if K ≤ H then Nat.card (Exact K) else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) _
  have natVer := counted.trans reindex
  exact_mod_cast natVer

end MO508996

namespace MO508996

open scoped BigOperators Classical
open OMA.S_mo_508996

/-- Any solution supplies a top-subgroup incidence certificate. In particular,
the finite arithmetic residual sacrifices no possible positive solutions. -/
theorem certificate_of_rigid :
    (type_of% @OMA.S_mo_508996.main) → OMA.R_mo_508996_R1.H1 := by
  classical
  rintro ⟨G, gr, fin, sim, hna, t, ht, htgen, hrig⟩
  let fg : Fintype G := Fintype.ofFinite _
  let fs : Fintype (Subgroup G) := Fintype.ofFinite _
  obtain ⟨w,hw⟩ := exists_top_weights G
  refine ⟨G,gr,fg,fs,sim,hna,t,w,ht,hw,?_⟩
  have hz : Function.Injective (MulAut.conj : G →* MulAut G) := by
    apply MulAut.conj.ker_eq_bot_iff.mp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MulAut.conj : G →* MulAut G).ker inferInstance with h | h
    · exact h
    · obtain ⟨a,b,hab⟩ := hna
      have ha : a ∈ MulAut.conj.ker := h ▸ Subgroup.mem_top a
      have hfix : (MulAut.conj a) b = b := DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) b
      change a*b*a⁻¹=b at hfix
      exact (hab (mul_inv_eq_iff_eq_mul.mp hfix)).elim
  have profile := (MarkCount508996.rigid_iff_profile_card t htgen hz).mp hrig
  let C (i : Fin 3) := {x : G | IsConj (t i) x}
  let E (K : Subgroup G) := {v : Fin 3 → G // (∀ i, v i ∈ C i) ∧ Subgroup.closure (Set.range v) = K}
  have equiv : E ⊤ ≃ MarkCount508996.Profile t :=
    Equiv.subtypeEquivRight fun _ => and_comm
  have hcard : Nat.card (E ⊤) = Nat.card G := (Nat.card_congr equiv).trans profile
  calc
    _ = ∑ H : Subgroup G, w H * ∑ K : Subgroup G,
          if K ≤ H then (Nat.card (E K) : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro H _
      rw [← measure_count G C H]
      rfl
    _ = (Nat.card (E ⊤) : ℤ) := isolateTopSupplement w (fun K => (Nat.card (E K) : ℤ)) hw
    _ = _ := by exact_mod_cast hcard

/-- Unconditional equivalence. Neither direction assumes the original
existence question or the existence of a certificate. -/
theorem rigid_iff_arithmetic_certificate :
    (type_of% @OMA.S_mo_508996.main) ↔ OMA.R_mo_508996_R1.H1 :=
  ⟨certificate_of_rigid, fun cert => OMA.R_mo_508996_R1.main cert measure_count⟩

#print axioms rigid_iff_arithmetic_certificate
end MO508996
