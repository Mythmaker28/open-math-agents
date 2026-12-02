import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable

/-!
# Comparing the counterexamples for MathOverflow 296656

The two topologies are copied verbatim from the public constructions. The
natural-number parity map is the one described by Gemini. Its Lean implementation
and the proofs below are an independent reconstruction by ChatGPT.

* Gemini, public commit ecb5a704361e112122e89468dde6c5d9ab07d32c in
  Mythmaker28/open-math-agents, proofs/mo-296656.lean, lines 15–45.
* xor2k, public commit 494ed951b0bbd85603258301a1073ea1ecd00574 in
  xor2k/open-math-agents, proofs/mo-296656.lean, lines 10–47.
-/

namespace OMA.Disproof_mo_296656

universe u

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

end OMA.Disproof_mo_296656

namespace HomeomorphMo296656

universe u

open Set Filter Topology OMA.Disproof_mo_296656

private abbrev LayeredSpace := Option (ℕ × Bool × ULift.{u} ℝ)

private def tail (n : ℕ) : Set LayeredSpace.{u} :=
  {x | match x with
    | none => False
    | some a => n ≤ a.1}

private lemma tail_antitone : Antitone (tail : ℕ → Set LayeredSpace.{u}) := by
  intro n m h x hx
  cases x with
  | none => exact hx
  | some a => exact h.trans hx

/-- The point `none` has neighborhoods containing a tail up to countably many exceptions. -/
local instance : TopologicalSpace LayeredSpace.{u} where
  IsOpen U := none ∈ U → ∃ n, (tail n \ U).Countable
  isOpen_univ := by
    intro _
    exact ⟨0, by simp⟩
  isOpen_inter := by
    intro U V hU hV hp
    obtain ⟨n, hn⟩ := hU hp.1
    obtain ⟨m, hm⟩ := hV hp.2
    refine ⟨max n m, (hn.union hm).mono ?_⟩
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inr ⟨tail_antitone (le_max_right n m) hx.1, fun hv => hx.2 ⟨h, hv⟩⟩
    · exact Or.inl ⟨tail_antitone (le_max_left n m) hx.1, h⟩
  isOpen_sUnion := by
    intro S hS hp
    obtain ⟨U, hU, hpU⟩ := mem_sUnion.mp hp
    obtain ⟨n, hn⟩ := hS U hU hpU
    refine ⟨n, hn.mono ?_⟩
    intro x hx
    exact ⟨hx.1, fun h => hx.2 (mem_sUnion_of_mem h hU)⟩

private lemma layered_isOpen {U : Set LayeredSpace.{u}} :
    IsOpen U ↔ (none ∈ U → ∃ n, (tail n \ U).Countable) := Iff.rfl

private def encode : LayeredSpace.{u} → Pt.{u}
  | none => none
  | some (n, b, r) => some (2 * n + (if b then 0 else 1), r)

private def decode : Pt.{u} → LayeredSpace.{u}
  | none => none
  | some (k, r) => some (k / 2, decide (k % 2 = 0), r)

private def parityEquiv : LayeredSpace.{u} ≃ Pt.{u} where
  toFun := encode
  invFun := decode
  left_inv := by
    rintro (_ | ⟨n, b, r⟩)
    · rfl
    · cases b <;> simp [encode, decode, Nat.mul_comm]
      omega
  right_inv := by
    rintro (_ | ⟨k, r⟩)
    · rfl
    · simp only [encode, decode, Option.some.injEq, Prod.mk.injEq, and_true]
      by_cases h : k % 2 = 0 <;> simp [h] <;> omega

/-- On the single-index side, the union of all excluded fibers beyond a given
threshold is a countable union of countable sets. -/
private lemma continuous_encode : Continuous (encode : LayeredSpace.{u} → Pt.{u}) := by
  rw [continuous_def]
  intro U hU
  apply layered_isOpen.mpr
  intro hp
  obtain ⟨N, hN⟩ := isOpen_iff_pt.mp hU hp
  let fiber (i : ℕ) : Set ℝ := {r | (some (N + i, ULift.up r) : Pt.{u}) ∉ U}
  let atLevel (i : ℕ) (r : ℝ) : Pt.{u} := some (N + i, ULift.up r)
  let exceptions : Set Pt.{u} := ⋃ i : ℕ, atLevel i '' fiber i
  have hc : exceptions.Countable := countable_iUnion fun i =>
    (hN (N + i) (by omega)).image (atLevel i)
  refine ⟨N, (hc.preimage parityEquiv.injective).mono ?_⟩
  rintro (_ | ⟨n, b, ⟨r⟩⟩) hx
  · exact hx.1.elim
  · have hn : N ≤ n := hx.1
    let k := 2 * n + (if b then 0 else 1)
    have hk : N + (k - N) = k := by dsimp [k]; omega
    change encode (some (n, b, ULift.up r)) ∈ exceptions
    apply mem_iUnion.mpr
    refine ⟨k - N, r, ?_, ?_⟩
    · change (some (N + (k - N), ULift.up r) : Pt.{u}) ∉ U
      rw [hk]
      exact hx.2
    · change some (N + (k - N), ULift.up r) = (some (k, ULift.up r) : Pt.{u})
      rw [hk]

/-- Conversely, each sufficiently late fiber injects into the excluded part
of one tail of the two-colored space. -/
private lemma continuous_decode : Continuous (decode : Pt.{u} → LayeredSpace.{u}) := by
  rw [continuous_def]
  intro V hV
  apply isOpen_iff_pt.mpr
  intro hp
  obtain ⟨M, hM⟩ := layered_isOpen.mp hV hp
  refine ⟨2 * M, fun k hk => ?_⟩
  let embed (r : ℝ) : LayeredSpace.{u} := decode (some (k, ULift.up r))
  have hinj : Function.Injective embed := by
    intro r s h
    simpa [embed, decode] using h
  refine (hM.preimage hinj).mono ?_
  intro r hr
  exact ⟨show M ≤ k / 2 by omega, hr⟩

/-- The public examples are homeomorphic by sending the two colors to even
and odd levels, respectively, and fixing the nonisolated point. -/
def layeredHomeomorphPt : LayeredSpace.{u} ≃ₜ Pt.{u} where
  toEquiv := parityEquiv
  continuous_toFun := continuous_encode
  continuous_invFun := continuous_decode

/-- The refutations' chosen halves correspond under the homeomorphism. -/
theorem layeredHomeomorphPt_half (n : ℕ) (b : Bool) (r : ULift.{u} ℝ) :
    (layeredHomeomorphPt (some (n, b, r))).any (fun a => decide (a.1 % 2 = 0)) = b := by
  cases b <;> simp [layeredHomeomorphPt, parityEquiv, encode]

end HomeomorphMo296656

#print axioms HomeomorphMo296656.layeredHomeomorphPt
#print axioms HomeomorphMo296656.layeredHomeomorphPt_half
