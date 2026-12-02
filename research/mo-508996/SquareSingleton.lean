import OMAStatements.S_mo_508996

/-! Rigidity makes the third entry a square when the first two entries
are conjugate. No assumption about the orders of the generators is used. -/
namespace SquareSingleton508996

open OMA.S_mo_508996

variable {G : Type} [Group G] {x y z : G}

private theorem ext_on_triple (hg : Generates ![x,y,z])
    (hc : Function.Injective (MulAut.conj : G →* MulAut G))
    {a b : G} (hx : (MulAut.conj a) x = (MulAut.conj b) x)
    (hy : (MulAut.conj a) y = (MulAut.conj b) y)
    (hz : (MulAut.conj a) z = (MulAut.conj b) z) : a = b := by
  apply hc
  have he : (MulAut.conj a).toMonoidHom = (MulAut.conj b).toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense hg
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  ext u
  exact DFunLike.congr_fun he u

private theorem generates_iff_members {x' y' z' : G} (hg : Generates ![x,y,z])
    (hx : x ∈ Subgroup.closure (Set.range (![x',y',z'] : Fin 3 → G)))
    (hy : y ∈ Subgroup.closure (Set.range (![x',y',z'] : Fin 3 → G)))
    (hz : z ∈ Subgroup.closure (Set.range (![x',y',z'] : Fin 3 → G))) :
    Generates ![x',y',z'] := by
  apply top_unique
  rw [← hg, Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem coordinate_mem (a b c : G) (i : Fin 3) :
    (![a,b,c] : Fin 3 → G) i ∈ Subgroup.closure (Set.range (![a,b,c] : Fin 3 → G)) :=
  Subgroup.subset_closure ⟨i,rfl⟩

theorem third_is_square_and_pair (hg : Generates ![x,y,z]) (hr : IsRigid ![x,y,z])
    (hc : Function.Injective (MulAut.conj : G →* MulAut G))
    (hxy : IsConj x y) :
    ∃ w : G, w ^ 2 = z ∧ (MulAut.conj w) x = y ∧
      (MulAut.conj w) y = z*x*z⁻¹ ∧ Subgroup.closure ({x,w} : Set G) = ⊤ := by
  let u := z*x*z⁻¹
  let H := Subgroup.closure (Set.range (![y,u,z] : Fin 3 → G))
  have hzH : z ∈ H := coordinate_mem y u z 2
  have huH : u ∈ H := coordinate_mem y u z 1
  have hxz : z⁻¹*u*z = x := by dsimp [u]; group
  have gen' : Generates ![y,u,z] := generates_iff_members hg
    (hxz ▸ H.mul_mem (H.mul_mem (H.inv_mem hzH) huH) hzH) (coordinate_mem y u z 0) hzH
  obtain ⟨w,h⟩ := hr ![y,u,z] gen' (by
    intro i
    fin_cases i
    · exact hxy
    · exact hxy.symm.trans (isConj_iff.mpr ⟨z,rfl⟩)
    · exact IsConj.refl _)
  have hwx : (MulAut.conj w) x = y := (h 0).symm
  have hwy : (MulAut.conj w) y = u := (h 1).symm
  have hwz : (MulAut.conj w) z = z := (h 2).symm
  have hw : w ^ 2 = z := by
    apply ext_on_triple hg hc
    · simp only [pow_two,map_mul,MulAut.mul_apply,hwx,hwy]
      rfl
    · rw [pow_two,map_mul,MulAut.mul_apply,hwy]
      change (MulAut.conj w) (z*x*z⁻¹) = z*y*z⁻¹
      rw [map_mul,map_mul,map_inv,hwz,hwx]
    · rw [pow_two,map_mul,MulAut.mul_apply,hwz,hwz]
      change z = z*z*z⁻¹
      group
  refine ⟨w,hw,hwx,hwy,?_⟩
  let P := Subgroup.closure ({x,w} : Set G)
  have hxP : x ∈ P := Subgroup.subset_closure (Set.mem_insert _ _)
  have hwP : w ∈ P := Subgroup.subset_closure (by simp)
  apply top_unique
  rw [← hg, Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact hxP
  · exact hwx ▸ P.mul_mem (P.mul_mem hwP hxP) (P.inv_mem hwP)
  · exact hw ▸ P.pow_mem hwP 2

theorem third_is_square (hg : Generates ![x,y,z]) (hr : IsRigid ![x,y,z])
    (hc : Function.Injective (MulAut.conj : G →* MulAut G))
    (hxy : IsConj x y) :
    ∃ w : G, w ^ 2 = z := by
  obtain ⟨w,hw,_⟩ := third_is_square_and_pair hg hr hc hxy
  exact ⟨w,hw⟩

/-- In a simple group, a generating pair with first entry nontrivial
yields the generating triple from the square-root parametrization. -/
theorem lifted_pair_generates [IsSimpleGroup G] {x w : G} (hx : x ≠ 1)
    (hpair : Subgroup.closure ({x,w} : Set G) = ⊤) :
    Generates ![x, (MulAut.conj w) x, w^2] := by
  let y := (MulAut.conj w) x
  let z := w^2
  let t : Fin 3 → G := ![x,y,z]
  let H := Subgroup.closure (Set.range t)
  have hxH : x ∈ H := coordinate_mem x y z 0
  have hyH : y ∈ H := coordinate_mem x y z 1
  have hzH : z ∈ H := coordinate_mem x y z 2
  have him (g : G) (h : ∀ i, (MulAut.conj g) (t i) ∈ H) :
      ∀ {a : G}, a ∈ H → (MulAut.conj g) a ∈ H := by
    have le : H ≤ H.comap (MulAut.conj g).toMonoidHom := by
      change Subgroup.closure (Set.range t) ≤ H.comap (MulAut.conj g).toMonoidHom
      rw [Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      exact h i
    exact fun _ ha => le ha
  have hfw (i : Fin 3) : (MulAut.conj w) (t i) ∈ H := by
    fin_cases i
    · exact hyH
    · have e : (MulAut.conj w) y = z*x*z⁻¹ := by simp only [y,z,pow_two,MulAut.conj_apply]; group
      exact e.symm ▸ H.mul_mem (H.mul_mem hzH hxH) (H.inv_mem hzH)
    · have e : (MulAut.conj w) z = z := by simp only [z,pow_two,MulAut.conj_apply]; group
      exact e.symm ▸ hzH
  have hbw (i : Fin 3) : (MulAut.conj w⁻¹) (t i) ∈ H := by
    fin_cases i
    · have e : (MulAut.conj w⁻¹) x = z⁻¹*y*z := by simp only [y,z,pow_two,MulAut.conj_apply]; group
      exact e.symm ▸ H.mul_mem (H.mul_mem (H.inv_mem hzH) hyH) hzH
    · have e : (MulAut.conj w⁻¹) y = x := by dsimp [y,MulAut.conj_apply]; group
      exact e.symm ▸ hxH
    · have e : (MulAut.conj w⁻¹) z = z := by simp only [z,pow_two,MulAut.conj_apply]; group
      exact e.symm ▸ hzH
  have hwN : w ∈ Subgroup.normalizer (H:Set G) := by
    refine Subgroup.mem_normalizer_iff.mpr fun a => ⟨him w hfw, ?_⟩
    intro ha
    have e := him w⁻¹ hbw ha
    simpa [MulAut.conj_apply,mul_assoc] using e
  have hu : H.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hpair,Subgroup.closure_le]
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | hw
    · exact Subgroup.le_normalizer hxH
    · obtain rfl := Set.mem_singleton_iff.mp hw
      exact hwN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hu with h | h
  · rw [h] at hxH
    exact (hx (Subgroup.mem_bot.mp hxH)).elim
  · exact h

/-- A centerless group admits at most one square root realizing the
shift x ↦ y ↦ z x z⁻¹ on a generating triple (x,y,z). -/
theorem root_unique (hg : Generates ![x,y,z])
    (hc : Function.Injective (MulAut.conj : G →* MulAut G))
    {a b : G} (ha : a^2=z) (hb : b^2=z)
    (hax : (MulAut.conj a) x=y) (hbx : (MulAut.conj b) x=y) : a=b := by
  apply ext_on_triple hg hc (hax.trans hbx.symm)
  · have ea : (MulAut.conj a) y = (MulAut.conj z) x := by
      rw [← hax, ← ha,pow_two,map_mul,MulAut.mul_apply]
    have eb : (MulAut.conj b) y = (MulAut.conj z) x := by
      rw [← hbx, ← hb,pow_two,map_mul,MulAut.mul_apply]
    exact ea.trans eb.symm
  · have ea : (MulAut.conj a) z=z := by rw [← ha,MulAut.conj_apply]; group
    have eb : (MulAut.conj b) z=z := by rw [← hb,MulAut.conj_apply]; group
    exact ea.trans eb.symm

/-- Rigidity of a triple arising from a pair forces transitivity on
all generating pairs of the same first and squared-second classes. -/
theorem rigid_lifts_conjugate [IsSimpleGroup G] {a w b v : G} (hb : b ≠ 1)
    (hc : Function.Injective (MulAut.conj : G →* MulAut G))
    (hr : IsRigid ![a, (MulAut.conj w) a, w^2])
    (hpair : Subgroup.closure ({b,v} : Set G) = ⊤)
    (hab : IsConj a b) (hwv : IsConj (w^2) (v^2)) :
    ∃ g : G, (MulAut.conj g) a = b ∧ (MulAut.conj g) w = v := by
  have hg := lifted_pair_generates hb hpair
  obtain ⟨g,he⟩ := hr ![b, (MulAut.conj v) b, v^2] hg (by
    intro i
    fin_cases i
    · exact hab
    · have hw : IsConj a ((MulAut.conj w) a) := isConj_iff.mpr ⟨w,rfl⟩
      have hv : IsConj b ((MulAut.conj v) b) := isConj_iff.mpr ⟨v,rfl⟩
      exact hw.symm.trans (hab.trans hv)
    · exact hwv)
  let e := MulAut.conj g
  have ha' : e a = b := (he 0).symm
  have hw' : e ((MulAut.conj w) a) = (MulAut.conj v) b := (he 1).symm
  have hz' : e (w^2) = v^2 := (he 2).symm
  refine ⟨g,ha',root_unique hg hc ((map_pow e w 2).symm.trans hz') rfl ?_ rfl⟩
  rw [← ha']
  change e w * e a * (e w)⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul]
  rw [ha']
  exact hw'

end SquareSingleton508996

#print axioms SquareSingleton508996.third_is_square_and_pair
#print axioms SquareSingleton508996.third_is_square

#print axioms SquareSingleton508996.lifted_pair_generates
#print axioms SquareSingleton508996.root_unique

#print axioms SquareSingleton508996.rigid_lifts_conjugate
