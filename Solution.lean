/-
Copyright 2026 Alp Albayrak.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdos Problem 827 — Upper Bound `n 4 ≤ 9` and Octahedral Lower Bound `7 ≤ n 4`

**What this file proves:**
1. `Erdos827.erdos_827.variants.n_four_le : n 4 ≤ 9` verbatim from
   `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/827.lean`),
   formalizing Theorem 1.2 of Martínez and Roldán-Pensado (2015): every set of 9 points in `ℝ²`
   in general position (no 3 collinear, no 4 concyclic) contains a 4-element subset whose 4
   triangles determine pairwise distinct circumradii. This proof uses zero `decide` and zero
   `native_decide` steps (`Nat.choose 9 4 = 126` and `Nat.choose 9 2 = 36` reduce by `rfl`).
2. `Erdos827.n_four_ge_seven : 7 ≤ n 4` and
   `Erdos827.seven_le_n_four_and_n_four_le_nine : 7 ≤ n 4 ∧ n 4 ≤ 9`, via the explicit 6-point
   centrally symmetric integer octahedral configuration
   `{(2, 3), (-2, -3), (1, 1), (-1, -1), (1, 0), (-1, 0)}` (antipodal pairs `±(2, 3), ±(1, 1), ±(1, 0)`)
   on the hyperbola `x² + x y - y² = 1`,
   where all 20 triples are non-collinear, all 15 quadruples are non-concyclic, all 8 transversal
   triangles share squared circumradius `R² = 25/2`, and all 15 four-element subsets contain two
   distinct triangles of equal circumradius (certified via finite integer `decide` checks over
   `Fin 6` and `Fin 15`).

**What this file does NOT prove:**
It does not prove the sharp upper bound `n 4 ≤ 7` (hence `n 4 = 7`), the `k = 5` bound
`n 5 ≤ 37` (`erdos_827.variants.n_five_le`), or the asymptotic bound `n_k = O(k^9)`
(`erdos_827.variants.martinez_roldan_pensado`).
-/

@[expose] public section

namespace Set

protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

def NonTrilinear {P : Type*} [AddTorsor ℝ² P] (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry

open EuclideanGeometry

namespace Erdos827

def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
    ∃ Y ⊆ X, Y.card = k ∧ HasDistinctCircumradii Y}

end Erdos827

end

public section

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos827

private lemma ext_r2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma dist_sq_eq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]

/-- Three non-collinear points in `ℝ²` determine at most one circle center and radius. -/
private lemma unique_circle_of_noncollinear {A B C : ℝ²}
    (hnc : ¬ Collinear ℝ ({A, B, C} : Set ℝ²))
    {r₁ r₂ : ℝ} (h₁ : OnCircleOfRadius {A, B, C} r₁) (h₂ : OnCircleOfRadius {A, B, C} r₂) :
    r₁ = r₂ := by
  obtain ⟨O₁, hO₁⟩ := h₁
  obtain ⟨O₂, hO₂⟩ := h₂
  have hA₁ : dist A O₁ = r₁ := hO₁ A (by simp)
  have hB₁ : dist B O₁ = r₁ := hO₁ B (by simp)
  have hC₁ : dist C O₁ = r₁ := hO₁ C (by simp)
  have hA₂ : dist A O₂ = r₂ := hO₂ A (by simp)
  have hB₂ : dist B O₂ = r₂ := hO₂ B (by simp)
  have hC₂ : dist C O₂ = r₂ := hO₂ C (by simp)
  have hOeq : O₁ = O₂ := by
    by_contra hne
    have hA₁s := dist_sq_eq_coords A O₁; rw [hA₁] at hA₁s
    have hB₁s := dist_sq_eq_coords B O₁; rw [hB₁] at hB₁s
    have hC₁s := dist_sq_eq_coords C O₁; rw [hC₁] at hC₁s
    have hA₂s := dist_sq_eq_coords A O₂; rw [hA₂] at hA₂s
    have hB₂s := dist_sq_eq_coords B O₂; rw [hB₂] at hB₂s
    have hC₂s := dist_sq_eq_coords C O₂; rw [hC₂] at hC₂s
    have h1 : (O₁ 0 - O₂ 0) * (B 0 - A 0) + (O₁ 1 - O₂ 1) * (B 1 - A 1) = 0 := by
      have id1 : 2 * ((O₁ 0 - O₂ 0) * (B 0 - A 0) + (O₁ 1 - O₂ 1) * (B 1 - A 1)) =
          ((A 0 - O₁ 0) ^ 2 + (A 1 - O₁ 1) ^ 2) - ((B 0 - O₁ 0) ^ 2 + (B 1 - O₁ 1) ^ 2) -
          (((A 0 - O₂ 0) ^ 2 + (A 1 - O₂ 1) ^ 2) - ((B 0 - O₂ 0) ^ 2 + (B 1 - O₂ 1) ^ 2)) := by ring
      rw [← hA₁s, ← hB₁s, ← hA₂s, ← hB₂s] at id1
      linarith
    have h2 : (O₁ 0 - O₂ 0) * (C 0 - A 0) + (O₁ 1 - O₂ 1) * (C 1 - A 1) = 0 := by
      have id2 : 2 * ((O₁ 0 - O₂ 0) * (C 0 - A 0) + (O₁ 1 - O₂ 1) * (C 1 - A 1)) =
          ((A 0 - O₁ 0) ^ 2 + (A 1 - O₁ 1) ^ 2) - ((C 0 - O₁ 0) ^ 2 + (C 1 - O₁ 1) ^ 2) -
          (((A 0 - O₂ 0) ^ 2 + (A 1 - O₂ 1) ^ 2) - ((C 0 - O₂ 0) ^ 2 + (C 1 - O₂ 1) ^ 2)) := by ring
      rw [← hA₁s, ← hC₁s, ← hA₂s, ← hC₂s] at id2
      linarith
    have hvne : O₁ 0 - O₂ 0 ≠ 0 ∨ O₁ 1 - O₂ 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (ext_r2 (by linarith) (by linarith))
    let w : ℝ² := WithLp.toLp 2 ![-(O₁ 1 - O₂ 1), O₁ 0 - O₂ 0]
    have hw0 : w 0 = -(O₁ 1 - O₂ 1) := rfl
    have hw1 : w 1 = O₁ 0 - O₂ 0 := rfl
    apply hnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨A, w, fun p hp ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp
    · rw [hp]; exact ⟨0, by simp⟩
    · rw [hp]
      rcases hvne with hv0 | hv1
      · refine ⟨(B 1 - A 1) / (O₁ 0 - O₂ 0), ext_r2 ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0]
          field_simp; linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw1]
          field_simp; ring
      · refine ⟨-(B 0 - A 0) / (O₁ 1 - O₂ 1), ext_r2 ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0]
          field_simp; ring
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw1]
          field_simp; linarith
    · rw [hp]
      rcases hvne with hv0 | hv1
      · refine ⟨(C 1 - A 1) / (O₁ 0 - O₂ 0), ext_r2 ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0]
          field_simp; linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw1]
          field_simp; ring
      · refine ⟨-(C 0 - A 0) / (O₁ 1 - O₂ 1), ext_r2 ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw0]
          field_simp; ring
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw1]
          field_simp; linarith
  rw [← hA₁, ← hA₂, hOeq]

/-- At most two circles of a given radius `r` pass through two distinct points `A, B ∈ ℝ²`. -/
private lemma at_most_two_centers {A B O₁ O₂ O₃ : ℝ²} {r : ℝ}
    (hAB : A ≠ B)
    (hA₁ : dist A O₁ = r) (hB₁ : dist B O₁ = r)
    (hA₂ : dist A O₂ = r) (hB₂ : dist B O₂ = r)
    (hA₃ : dist A O₃ = r) (hB₃ : dist B O₃ = r) :
    O₁ = O₂ ∨ O₁ = O₃ ∨ O₂ = O₃ := by
  have hd : B 0 - A 0 ≠ 0 ∨ B 1 - A 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hAB (ext_r2 (by linarith) (by linarith))
  have eA₁ := dist_sq_eq_coords A O₁; rw [hA₁] at eA₁
  have eB₁ := dist_sq_eq_coords B O₁; rw [hB₁] at eB₁
  have eA₂ := dist_sq_eq_coords A O₂; rw [hA₂] at eA₂
  have eB₂ := dist_sq_eq_coords B O₂; rw [hB₂] at eB₂
  have eA₃ := dist_sq_eq_coords A O₃; rw [hA₃] at eA₃
  have eB₃ := dist_sq_eq_coords B O₃; rw [hB₃] at eB₃
  let m0 := (A 0 + B 0) / 2
  let m1 := (A 1 + B 1) / 2
  let d0 := B 0 - A 0
  let d1 := B 1 - A 1
  have p1 : d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1) = 0 := by
    have h : 2 * (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) =
        ((A 0 - O₁ 0) ^ 2 + (A 1 - O₁ 1) ^ 2) - ((B 0 - O₁ 0) ^ 2 + (B 1 - O₁ 1) ^ 2) := by
      dsimp [m0, m1, d0, d1]; ring
    rw [← eA₁, ← eB₁] at h; linarith
  have p2 : d0 * (O₂ 0 - m0) + d1 * (O₂ 1 - m1) = 0 := by
    have h : 2 * (d0 * (O₂ 0 - m0) + d1 * (O₂ 1 - m1)) =
        ((A 0 - O₂ 0) ^ 2 + (A 1 - O₂ 1) ^ 2) - ((B 0 - O₂ 0) ^ 2 + (B 1 - O₂ 1) ^ 2) := by
      dsimp [m0, m1, d0, d1]; ring
    rw [← eA₂, ← eB₂] at h; linarith
  have p3 : d0 * (O₃ 0 - m0) + d1 * (O₃ 1 - m1) = 0 := by
    have h : 2 * (d0 * (O₃ 0 - m0) + d1 * (O₃ 1 - m1)) =
        ((A 0 - O₃ 0) ^ 2 + (A 1 - O₃ 1) ^ 2) - ((B 0 - O₃ 0) ^ 2 + (B 1 - O₃ 1) ^ 2) := by
      dsimp [m0, m1, d0, d1]; ring
    rw [← eA₃, ← eB₃] at h; linarith
  have q12 : (O₁ 0 - m0) ^ 2 + (O₁ 1 - m1) ^ 2 - ((O₂ 0 - m0) ^ 2 + (O₂ 1 - m1) ^ 2) = 0 := by
    have h : 2 * ((O₁ 0 - m0) ^ 2 + (O₁ 1 - m1) ^ 2 - ((O₂ 0 - m0) ^ 2 + (O₂ 1 - m1) ^ 2)) =
        ((A 0 - O₁ 0) ^ 2 + (A 1 - O₁ 1) ^ 2 + ((B 0 - O₁ 0) ^ 2 + (B 1 - O₁ 1) ^ 2)) -
        ((A 0 - O₂ 0) ^ 2 + (A 1 - O₂ 1) ^ 2 + ((B 0 - O₂ 0) ^ 2 + (B 1 - O₂ 1) ^ 2)) := by
      dsimp [m0, m1]; ring
    rw [← eA₁, ← eB₁, ← eA₂, ← eB₂] at h; linarith
  have q13 : (O₁ 0 - m0) ^ 2 + (O₁ 1 - m1) ^ 2 - ((O₃ 0 - m0) ^ 2 + (O₃ 1 - m1) ^ 2) = 0 := by
    have h : 2 * ((O₁ 0 - m0) ^ 2 + (O₁ 1 - m1) ^ 2 - ((O₃ 0 - m0) ^ 2 + (O₃ 1 - m1) ^ 2)) =
        ((A 0 - O₁ 0) ^ 2 + (A 1 - O₁ 1) ^ 2 + ((B 0 - O₁ 0) ^ 2 + (B 1 - O₁ 1) ^ 2)) -
        ((A 0 - O₃ 0) ^ 2 + (A 1 - O₃ 1) ^ 2 + ((B 0 - O₃ 0) ^ 2 + (B 1 - O₃ 1) ^ 2)) := by
      dsimp [m0, m1]; ring
    rw [← eA₁, ← eB₁, ← eA₃, ← eB₃] at h; linarith
  rcases hd with hd0 | hd1
  · have hpos : d0 ^ 2 + d1 ^ 2 ≠ 0 := by positivity
    have hy12 : (O₁ 1 - m1) ^ 2 = (O₂ 1 - m1) ^ 2 := by
      have hmul : (d0 ^ 2 + d1 ^ 2) * ((O₁ 1 - m1) ^ 2 - (O₂ 1 - m1) ^ 2) =
          d0 ^ 2 * ((O₁ 0 - m0) ^ 2 + (O₁ 1 - m1) ^ 2 - ((O₂ 0 - m0) ^ 2 + (O₂ 1 - m1) ^ 2)) -
          (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) * (d0 * (O₁ 0 - m0) - d1 * (O₁ 1 - m1)) +
          (d0 * (O₂ 0 - m0) + d1 * (O₂ 1 - m1)) * (d0 * (O₂ 0 - m0) - d1 * (O₂ 1 - m1)) := by ring
      rw [q12, p1, p2] at hmul
      have h0 : (d0 ^ 2 + d1 ^ 2) * ((O₁ 1 - m1) ^ 2 - (O₂ 1 - m1) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h; exact absurd h hpos; linarith
    have hy13 : (O₁ 1 - m1) ^ 2 = (O₃ 1 - m1) ^ 2 := by
      have hmul : (d0 ^ 2 + d1 ^ 2) * ((O₁ 1 - m1) ^ 2 - (O₃ 1 - m1) ^ 2) =
          d0 ^ 2 * ((O₁ 0 - m0) ^ 2 + (O₁ 1 - m1) ^ 2 - ((O₃ 0 - m0) ^ 2 + (O₃ 1 - m1) ^ 2)) -
          (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) * (d0 * (O₁ 0 - m0) - d1 * (O₁ 1 - m1)) +
          (d0 * (O₃ 0 - m0) + d1 * (O₃ 1 - m1)) * (d0 * (O₃ 0 - m0) - d1 * (O₃ 1 - m1)) := by ring
      rw [q13, p1, p3] at hmul
      have h0 : (d0 ^ 2 + d1 ^ 2) * ((O₁ 1 - m1) ^ 2 - (O₃ 1 - m1) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h; exact absurd h hpos; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy12 with h12 | h12
    · left; refine ext_r2 ?_ (by linarith)
      have h0 : d0 * (O₁ 0 - O₂ 0) = (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) -
          (d0 * (O₂ 0 - m0) + d1 * (O₂ 1 - m1)) - d1 * ((O₁ 1 - m1) - (O₂ 1 - m1)) := by ring
      rw [p1, p2, h12] at h0
      have h0' : d0 * (O₁ 0 - O₂ 0) = 0 := by linarith
      rcases mul_eq_zero.mp h0' with h | h; exact absurd h hd0; linarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy13 with h13 | h13
      · right; left; refine ext_r2 ?_ (by linarith)
        have h0 : d0 * (O₁ 0 - O₃ 0) = (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) -
            (d0 * (O₃ 0 - m0) + d1 * (O₃ 1 - m1)) - d1 * ((O₁ 1 - m1) - (O₃ 1 - m1)) := by ring
        rw [p1, p3, h13] at h0
        have h0' : d0 * (O₁ 0 - O₃ 0) = 0 := by linarith
        rcases mul_eq_zero.mp h0' with h | h; exact absurd h hd0; linarith
      · right; right; refine ext_r2 ?_ (by linarith)
        have h23 : O₂ 1 - m1 = O₃ 1 - m1 := by linarith
        have h0 : d0 * (O₂ 0 - O₃ 0) = (d0 * (O₂ 0 - m0) + d1 * (O₂ 1 - m1)) -
            (d0 * (O₃ 0 - m0) + d1 * (O₃ 1 - m1)) - d1 * ((O₂ 1 - m1) - (O₃ 1 - m1)) := by ring
        rw [p2, p3, h23] at h0
        have h0' : d0 * (O₂ 0 - O₃ 0) = 0 := by linarith
        rcases mul_eq_zero.mp h0' with h | h; exact absurd h hd0; linarith
  · have hpos : d0 ^ 2 + d1 ^ 2 ≠ 0 := by positivity
    have hx12 : (O₁ 0 - m0) ^ 2 = (O₂ 0 - m0) ^ 2 := by
      have hmul : (d0 ^ 2 + d1 ^ 2) * ((O₁ 0 - m0) ^ 2 - (O₂ 0 - m0) ^ 2) =
          d1 ^ 2 * ((O₁ 0 - m0) ^ 2 + (O₁ 1 - m1) ^ 2 - ((O₂ 0 - m0) ^ 2 + (O₂ 1 - m1) ^ 2)) -
          (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) * (d1 * (O₁ 1 - m1) - d0 * (O₁ 0 - m0)) +
          (d0 * (O₂ 0 - m0) + d1 * (O₂ 1 - m1)) * (d1 * (O₂ 1 - m1) - d0 * (O₂ 0 - m0)) := by ring
      rw [q12, p1, p2] at hmul
      have h0 : (d0 ^ 2 + d1 ^ 2) * ((O₁ 0 - m0) ^ 2 - (O₂ 0 - m0) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h; exact absurd h hpos; linarith
    have hx13 : (O₁ 0 - m0) ^ 2 = (O₃ 0 - m0) ^ 2 := by
      have hmul : (d0 ^ 2 + d1 ^ 2) * ((O₁ 0 - m0) ^ 2 - (O₃ 0 - m0) ^ 2) =
          d1 ^ 2 * ((O₁ 0 - m0) ^ 2 + (O₁ 1 - m1) ^ 2 - ((O₃ 0 - m0) ^ 2 + (O₃ 1 - m1) ^ 2)) -
          (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) * (d1 * (O₁ 1 - m1) - d0 * (O₁ 0 - m0)) +
          (d0 * (O₃ 0 - m0) + d1 * (O₃ 1 - m1)) * (d1 * (O₃ 1 - m1) - d0 * (O₃ 0 - m0)) := by ring
      rw [q13, p1, p3] at hmul
      have h0 : (d0 ^ 2 + d1 ^ 2) * ((O₁ 0 - m0) ^ 2 - (O₃ 0 - m0) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h; exact absurd h hpos; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx12 with h12 | h12
    · left; refine ext_r2 (by linarith) ?_
      have h0 : d1 * (O₁ 1 - O₂ 1) = (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) -
          (d0 * (O₂ 0 - m0) + d1 * (O₂ 1 - m1)) - d0 * ((O₁ 0 - m0) - (O₂ 0 - m0)) := by ring
      rw [p1, p2, h12] at h0
      have h0' : d1 * (O₁ 1 - O₂ 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0' with h | h; exact absurd h hd1; linarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx13 with h13 | h13
      · right; left; refine ext_r2 (by linarith) ?_
        have h0 : d1 * (O₁ 1 - O₃ 1) = (d0 * (O₁ 0 - m0) + d1 * (O₁ 1 - m1)) -
            (d0 * (O₃ 0 - m0) + d1 * (O₃ 1 - m1)) - d0 * ((O₁ 0 - m0) - (O₃ 0 - m0)) := by ring
        rw [p1, p3, h13] at h0
        have h0' : d1 * (O₁ 1 - O₃ 1) = 0 := by linarith
        rcases mul_eq_zero.mp h0' with h | h; exact absurd h hd1; linarith
      · right; right; refine ext_r2 (by linarith) ?_
        have h23 : O₂ 0 - m0 = O₃ 0 - m0 := by linarith
        have h0 : d1 * (O₂ 1 - O₃ 1) = (d0 * (O₂ 0 - m0) + d1 * (O₂ 1 - m1)) -
            (d0 * (O₃ 0 - m0) + d1 * (O₃ 1 - m1)) - d0 * ((O₂ 0 - m0) - (O₃ 0 - m0)) := by ring
        rw [p2, p3, h23] at h0
        have h0' : d1 * (O₂ 1 - O₃ 1) = 0 := by linarith
        rcases mul_eq_zero.mp h0' with h | h; exact absurd h hd1; linarith

/-- Three triangles sharing an edge `{A, B}` with the same circumradius force 4 concyclic points. -/
private lemma no_three_same_radius_on_edge {X : Finset ℝ²} (hgp : InGeneralPosition (X : Set ℝ²))
    {A B C D E : ℝ²}
    (hA : A ∈ X) (hB : B ∈ X) (hC : C ∈ X) (hD : D ∈ X) (hE : E ∈ X)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hAE : A ≠ E)
    (hBC : B ≠ C) (hBD : B ≠ D) (hBE : B ≠ E)
    (hCD : C ≠ D) (hCE : C ≠ E) (hDE : D ≠ E)
    {r₁ r₂ : ℝ}
    (hABC₁ : OnCircleOfRadius {A, B, C} r₁) (hABD₁ : OnCircleOfRadius {A, B, D} r₁)
    (hABC₂ : OnCircleOfRadius {A, B, C} r₂) (hABE₂ : OnCircleOfRadius {A, B, E} r₂) :
    False := by
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set ℝ²) :=
    hgp.1 hA hB hC hAB hBC hAC
  have hr : r₁ = r₂ := unique_circle_of_noncollinear hnc hABC₁ hABC₂
  subst hr
  obtain ⟨O₁, hO₁⟩ := hABC₁
  obtain ⟨O₂, hO₂⟩ := hABD₁
  obtain ⟨O₃, hO₃⟩ := hABE₂
  have hcases := at_most_two_centers hAB
    (hO₁ A (by simp)) (hO₁ B (by simp))
    (hO₂ A (by simp)) (hO₂ B (by simp))
    (hO₃ A (by simp)) (hO₃ B (by simp))
  have four_concyclic (P Q R S : ℝ²) (hP : P ∈ X) (hQ : Q ∈ X) (hR : R ∈ X) (hS : S ∈ X)
      (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hQR : Q ≠ R) (hQS : Q ≠ S) (hRS : R ≠ S)
      (O : ℝ²) (hPO : dist P O = r₁) (hQO : dist Q O = r₁)
      (hRO : dist R O = r₁) (hSO : dist S O = r₁) : False := by
    have hsub : ({P, Q, R, S} : Set ℝ²) ⊆ (X : Set ℝ²) := by
      intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({P, Q, R, S} : Set ℝ²).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hPQ, hPR, hPS])]
      rw [Set.ncard_insert_of_notMem (by simp [hQR, hQS])]
      rw [Set.ncard_insert_of_notMem (by simp [hRS])]
      simp
    apply hgp.2 {P, Q, R, S} hsub hcard
    refine ⟨O, r₁, fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  rcases hcases with rfl | rfl | rfl
  · exact four_concyclic A B C D hA hB hC hD hAB hAC hAD hBC hBD hCD O₁
      (hO₁ A (by simp)) (hO₁ B (by simp)) (hO₁ C (by simp)) (hO₂ D (by simp))
  · exact four_concyclic A B C E hA hB hC hE hAB hAC hAE hBC hBE hCE O₁
      (hO₁ A (by simp)) (hO₁ B (by simp)) (hO₁ C (by simp)) (hO₃ E (by simp))
  · exact four_concyclic A B D E hA hB hD hE hAB hAD hAE hBD hBE hDE O₂
      (hO₂ A (by simp)) (hO₂ B (by simp)) (hO₂ D (by simp)) (hO₃ E (by simp))

private lemma nine_good (X : Finset ℝ²) (hX : X.card = 9) (hgp : InGeneralPosition (X : Set ℝ²)) :
    ∃ Y ⊆ X, Y.card = 4 ∧ HasDistinctCircumradii Y := by
  by_contra hno
  push Not at hno
  have hpair : ∀ G ∈ X.powersetCard 4,
      ∃ P ∈ X.powersetCard 2, P ⊆ G ∧ ∃ r : ℝ,
        ∀ x ∈ G \ P, OnCircleOfRadius (insert x P) r := by
    intro G hG
    rw [Finset.mem_powersetCard] at hG
    have hnot := hno G hG.1 hG.2
    unfold HasDistinctCircumradii at hnot
    push Not at hnot
    obtain ⟨T, hTG, T', hT'G, hT3, hT'3, hTT', r, hTr, hT'r⟩ := hnot
    have hunion_le : (T ∪ T').card ≤ 4 := (Finset.card_le_card (Finset.union_subset hTG hT'G)).trans_eq hG.2
    have hne_sub : ¬ T ⊆ T' := fun h ↦ hTT' (Finset.eq_of_subset_of_card_le h (by omega))
    have hinter_le : (T ∩ T').card ≤ 2 := by
      have hlt : (T ∩ T').card < 3 := by
        rw [← hT3]
        exact Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne
          (fun h ↦ hne_sub (h ▸ Finset.inter_subset_right)))
      omega
    have hinter_card : (T ∩ T').card = 2 := by
      have := Finset.card_union_add_card_inter T T'
      omega
    refine ⟨T ∩ T', Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left.trans (hTG.trans hG.1), hinter_card⟩,
      Finset.inter_subset_left.trans hTG, r, fun x hx ↦ ?_⟩
    have hunion_eq : T ∪ T' = G := Finset.eq_of_subset_of_card_le (Finset.union_subset hTG hT'G) (by
      have := Finset.card_union_add_card_inter T T'; omega)
    have hxG : x ∈ G := (Finset.mem_sdiff.mp hx).1
    have hxP : x ∉ T ∩ T' := (Finset.mem_sdiff.mp hx).2
    rw [← hunion_eq, Finset.mem_union] at hxG
    rcases hxG with hxT | hxT'
    · have hsub : insert x (T ∩ T') ⊆ T := Finset.insert_subset hxT Finset.inter_subset_left
      have heq : insert x (T ∩ T') = T := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem hxP, hinter_card, hT3])
      rwa [heq]
    · have hsub : insert x (T ∩ T') ⊆ T' := Finset.insert_subset hxT' Finset.inter_subset_right
      have heq : insert x (T ∩ T') = T' := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem hxP, hinter_card, hT'3])
      rwa [heq]
  classical
  let f : Finset ℝ² → Finset ℝ² := fun G ↦
    if h : G ∈ X.powersetCard 4 then (hpair G h).choose else ∅
  have hf_eq : ∀ G (hG : G ∈ X.powersetCard 4), f G = (hpair G hG).choose := fun G hG ↦ by
    dsimp only [f]; split_ifs; rfl
  have hf_mem : ∀ G ∈ X.powersetCard 4, f G ∈ X.powersetCard 2 := fun G hG ↦ by
    rw [hf_eq G hG]; exact (hpair G hG).choose_spec.1
  have hf_sub : ∀ G ∈ X.powersetCard 4, f G ⊆ G := fun G hG ↦ by
    rw [hf_eq G hG]; exact (hpair G hG).choose_spec.2.1
  have hf_rad : ∀ G ∈ X.powersetCard 4, ∃ r : ℝ, ∀ x ∈ G \ f G, OnCircleOfRadius (insert x (f G)) r :=
    fun G hG ↦ by rw [hf_eq G hG]; exact (hpair G hG).choose_spec.2.2
  have hcard4 : (X.powersetCard 4).card = 126 := by
    rw [Finset.card_powersetCard, hX]; rfl
  have hcard2 : (X.powersetCard 2).card = 36 := by
    rw [Finset.card_powersetCard, hX]; rfl
  have hpig : (X.powersetCard 2).card * 3 < (X.powersetCard 4).card := by omega
  obtain ⟨P, hP, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf_mem hpig
  set F := (X.powersetCard 4).filter (fun G ↦ f G = P)
  have hnot_disj : ¬ (F : Set (Finset ℝ²)).PairwiseDisjoint (fun G ↦ G \ P) := by
    intro hdisj
    have hbi_sub : F.biUnion (fun G ↦ G \ P) ⊆ X \ P := by
      intro x hx
      obtain ⟨G, hGF, hxGP⟩ := Finset.mem_biUnion.mp hx
      have hG4 := (Finset.mem_filter.mp hGF).1
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_powersetCard.mp hG4).1 (Finset.mem_sdiff.mp hxGP).1,
        (Finset.mem_sdiff.mp hxGP).2⟩
    have hbi_card : (F.biUnion (fun G ↦ G \ P)).card = ∑ G ∈ F, (G \ P).card :=
      Finset.card_biUnion hdisj
    have hsum : ∑ G ∈ F, (G \ P).card = 2 * F.card := by
      have h2 : ∀ G ∈ F, (G \ P).card = 2 := by
        intro G hGF
        obtain ⟨hG4, hGP⟩ := Finset.mem_filter.mp hGF
        have hPG : P ⊆ G := hGP ▸ hf_sub G hG4
        have := Finset.card_sdiff_add_card_eq_card hPG
        have := (Finset.mem_powersetCard.mp hG4).2
        have := (Finset.mem_powersetCard.mp hP).2
        omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hXP : (X \ P).card = 7 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.mem_powersetCard.mp hP).1
      have := (Finset.mem_powersetCard.mp hP).2
      omega
    have hle := Finset.card_le_card hbi_sub
    omega
  unfold Set.PairwiseDisjoint Set.Pairwise at hnot_disj
  push Not at hnot_disj
  obtain ⟨G₁, hG₁F, G₂, hG₂F, hG₁₂, hnd⟩ := hnot_disj
  rw [Function.onFun, Finset.not_disjoint_iff] at hnd
  obtain ⟨C, hCG₁, hCG₂⟩ := hnd
  obtain ⟨hG₁4, hfG₁⟩ := Finset.mem_filter.mp hG₁F
  obtain ⟨hG₂4, hfG₂⟩ := Finset.mem_filter.mp hG₂F
  have hPG₁ : P ⊆ G₁ := hfG₁ ▸ hf_sub G₁ hG₁4
  have hPG₂ : P ⊆ G₂ := hfG₂ ▸ hf_sub G₂ hG₂4
  have hG₁P_card : (G₁ \ P).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hPG₁
    have := (Finset.mem_powersetCard.mp hG₁4).2
    have := (Finset.mem_powersetCard.mp hP).2
    omega
  have hG₂P_card : (G₂ \ P).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hPG₂
    have := (Finset.mem_powersetCard.mp hG₂4).2
    have := (Finset.mem_powersetCard.mp hP).2
    omega
  obtain ⟨A, B, hAB, hPeq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
  have hD_ex : ∃ D ∈ G₁ \ P, D ≠ C := by
    have hcard : ((G₁ \ P).erase C).card = 1 := by rw [Finset.card_erase_of_mem hCG₁, hG₁P_card]
    obtain ⟨D, hD⟩ := Finset.card_eq_one.mp hcard
    have hDm : D ∈ (G₁ \ P).erase C := by rw [hD]; simp
    exact ⟨D, (Finset.mem_erase.mp hDm).2, (Finset.mem_erase.mp hDm).1⟩
  have hE_ex : ∃ E ∈ G₂ \ P, E ≠ C := by
    have hcard : ((G₂ \ P).erase C).card = 1 := by rw [Finset.card_erase_of_mem hCG₂, hG₂P_card]
    obtain ⟨E, hE⟩ := Finset.card_eq_one.mp hcard
    have hEm : E ∈ (G₂ \ P).erase C := by rw [hE]; simp
    exact ⟨E, (Finset.mem_erase.mp hEm).2, (Finset.mem_erase.mp hEm).1⟩
  obtain ⟨D, hDG₁, hDC⟩ := hD_ex
  obtain ⟨E, hEG₂, hEC⟩ := hE_ex
  have hG₁P_eq : G₁ \ P = {C, D} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hCG₁
      · exact Finset.mem_singleton.mp hx ▸ hDG₁
    · rw [hG₁P_card, Finset.card_pair hDC.symm]
  have hG₂P_eq : G₂ \ P = {C, E} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hCG₂
      · exact Finset.mem_singleton.mp hx ▸ hEG₂
    · rw [hG₂P_card, Finset.card_pair hEC.symm]
  have hDE : D ≠ E := by
    intro hde
    apply hG₁₂
    have h1 : G₁ = (G₁ \ P) ∪ P := (Finset.sdiff_union_of_subset hPG₁).symm
    have h2 : G₂ = (G₂ \ P) ∪ P := (Finset.sdiff_union_of_subset hPG₂).symm
    rw [h1, h2, hG₁P_eq, hG₂P_eq, hde]
  have hA : A ∈ X := (Finset.mem_powersetCard.mp hP).1 (by rw [hPeq]; simp)
  have hB : B ∈ X := (Finset.mem_powersetCard.mp hP).1 (by rw [hPeq]; simp)
  have hC : C ∈ X := (Finset.mem_powersetCard.mp hG₁4).1 (Finset.mem_sdiff.mp hCG₁).1
  have hD : D ∈ X := (Finset.mem_powersetCard.mp hG₁4).1 (Finset.mem_sdiff.mp hDG₁).1
  have hE : E ∈ X := (Finset.mem_powersetCard.mp hG₂4).1 (Finset.mem_sdiff.mp hEG₂).1
  have hCP : C ∉ P := (Finset.mem_sdiff.mp hCG₁).2
  have hDP : D ∉ P := (Finset.mem_sdiff.mp hDG₁).2
  have hEP : E ∉ P := (Finset.mem_sdiff.mp hEG₂).2
  rw [hPeq] at hCP hDP hEP
  have hAC : A ≠ C := fun h ↦ hCP (by simp [h])
  have hBC : B ≠ C := fun h ↦ hCP (by simp [h])
  have hAD : A ≠ D := fun h ↦ hDP (by simp [h])
  have hBD : B ≠ D := fun h ↦ hDP (by simp [h])
  have hAE : A ≠ E := fun h ↦ hEP (by simp [h])
  have hBE : B ≠ E := fun h ↦ hEP (by simp [h])
  obtain ⟨r₁, hr₁⟩ := hf_rad G₁ hG₁4
  obtain ⟨r₂, hr₂⟩ := hf_rad G₂ hG₂4
  rw [hfG₁] at hr₁
  rw [hfG₂] at hr₂
  have mk_triple : ∀ (Z : ℝ²) (r : ℝ), OnCircleOfRadius (insert Z P) r → OnCircleOfRadius {A, B, Z} r := by
    intro Z r ⟨O, hO⟩
    refine ⟨O, fun p hp ↦ hO p ?_⟩
    rw [hPeq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  have hABC₁ : OnCircleOfRadius {A, B, C} r₁ := mk_triple C r₁ (hr₁ C hCG₁)
  have hABD₁ : OnCircleOfRadius {A, B, D} r₁ := mk_triple D r₁ (hr₁ D hDG₁)
  have hABC₂ : OnCircleOfRadius {A, B, C} r₂ := mk_triple C r₂ (hr₂ C hCG₂)
  have hABE₂ : OnCircleOfRadius {A, B, E} r₂ := mk_triple E r₂ (hr₂ E hEG₂)
  exact no_three_same_radius_on_edge hgp hA hB hC hD hE
    hAB hAC hAD hAE hBC hBD hBE hDC.symm hEC.symm hDE
    hABC₁ hABD₁ hABC₂ hABE₂

/--
Martínez and Roldán-Pensado [MaRo15, Theorem 1.2] show that $n_4 \leq 9$.
-/
theorem erdos_827.variants.n_four_le : n 4 ≤ 9 :=
  Nat.sInf_le nine_good

/-! ### Companion Lower Bound `7 ≤ n 4` via Integer Octahedral Six-Point Configuration -/

private def octZ : Fin 6 → ℤ × ℤ
  | 0 => (2, 3)
  | 1 => (-2, -3)
  | 2 => (1, 1)
  | 3 => (-1, -1)
  | 4 => (1, 0)
  | 5 => (-1, 0)

private noncomputable def octPt (i : Fin 6) : ℝ² :=
  WithLp.toLp 2 ![((octZ i).1 : ℝ), ((octZ i).2 : ℝ)]

private lemma octPt_zero (i : Fin 6) : octPt i 0 = ((octZ i).1 : ℝ) := rfl
private lemma octPt_one (i : Fin 6) : octPt i 1 = ((octZ i).2 : ℝ) := rfl

private lemma octZ_inj : ∀ i j : Fin 6, octZ i = octZ j → i = j := by decide

private lemma octPt_injective : Function.Injective octPt := by
  intro i j hij
  have h0 : ((octZ i).1 : ℝ) = ((octZ j).1 : ℝ) := congr_arg (fun v : ℝ² ↦ v 0) hij
  have h1 : ((octZ i).2 : ℝ) = ((octZ j).2 : ℝ) := congr_arg (fun v : ℝ² ↦ v 1) hij
  exact octZ_inj i j (Prod.ext (Int.cast_injective h0) (Int.cast_injective h1))

private noncomputable def octFinset : Finset ℝ² := Finset.univ.image octPt

private lemma octFinset_card : octFinset.card = 6 := by
  rw [octFinset, Finset.card_image_of_injective _ octPt_injective, Finset.card_univ,
    Fintype.card_fin]

private def det3Z (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma octZ_det3_ne_zero :
    ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k → det3Z (octZ i) (octZ j) (octZ k) ≠ 0 := by
  decide

private lemma not_collinear_of_det_ne_zero {A B C : ℝ²}
    (hdet : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0) :
    ¬ Collinear ℝ ({A, B, C} : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hp⟩ := hcol
  obtain ⟨tA, htA⟩ := hp A (by simp)
  obtain ⟨tB, htB⟩ := hp B (by simp)
  obtain ⟨tC, htC⟩ := hp C (by simp)
  have hA0 : A 0 = tA * v 0 + p₀ 0 := by
    rw [htA]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hA1 : A 1 = tA * v 1 + p₀ 1 := by
    rw [htA]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hB0 : B 0 = tB * v 0 + p₀ 0 := by
    rw [htB]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hB1 : B 1 = tB * v 1 + p₀ 1 := by
    rw [htB]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hC0 : C 0 = tC * v 0 + p₀ 0 := by
    rw [htC]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hC1 : C 1 = tC * v 1 + p₀ 1 := by
    rw [htC]; simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  apply hdet
  rw [hA0, hA1, hB0, hB1, hC0, hC1]
  ring

private lemma octFinset_nonTrilinear : NonTrilinear (octFinset : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz
  simp only [octFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy hz
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  have hij : i ≠ j := fun h ↦ hxy (congr_arg octPt h)
  have hjk : j ≠ k := fun h ↦ hyz (congr_arg octPt h)
  have hik : i ≠ k := fun h ↦ hxz (congr_arg octPt h)
  apply not_collinear_of_det_ne_zero
  have hZ : ((det3Z (octZ i) (octZ j) (octZ k) : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (octZ_det3_ne_zero i j k hij hjk hik)
  dsimp only [det3Z] at hZ
  push_cast at hZ
  exact hZ

private def liftSqZ (a : ℤ × ℤ) : ℤ := a.1 ^ 2 + a.2 ^ 2

private def det4Z (a b c d : ℤ × ℤ) : ℤ :=
  let x1 := b.1 - a.1; let y1 := b.2 - a.2; let z1 := liftSqZ b - liftSqZ a
  let x2 := c.1 - a.1; let y2 := c.2 - a.2; let z2 := liftSqZ c - liftSqZ a
  let x3 := d.1 - a.1; let y3 := d.2 - a.2; let z3 := liftSqZ d - liftSqZ a
  x1 * (y2 * z3 - y3 * z2) - y1 * (x2 * z3 - x3 * z2) + z1 * (x2 * y3 - x3 * y2)

private lemma octZ_det4_ne_zero :
    ∀ i₁ i₂ i₃ i₄ : Fin 6,
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₁ ≠ i₄ → i₂ ≠ i₃ → i₂ ≠ i₄ → i₃ ≠ i₄ →
        det4Z (octZ i₁) (octZ i₂) (octZ i₃) (octZ i₄) ≠ 0 := by
  decide

private lemma det4R_eq_zero_of_eq_dist {A B C D O : ℝ²} {r : ℝ}
    (hA : dist A O = r) (hB : dist B O = r) (hC : dist C O = r) (hD : dist D O = r) :
    let x1 := B 0 - A 0; let y1 := B 1 - A 1; let z1 := (B 0 ^ 2 + B 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2)
    let x2 := C 0 - A 0; let y2 := C 1 - A 1; let z2 := (C 0 ^ 2 + C 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2)
    let x3 := D 0 - A 0; let y3 := D 1 - A 1; let z3 := (D 0 ^ 2 + D 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2)
    x1 * (y2 * z3 - y3 * z2) - y1 * (x2 * z3 - x3 * z2) + z1 * (x2 * y3 - x3 * y2) = 0 := by
  have sA := dist_sq_eq_coords A O; rw [hA] at sA
  have sB := dist_sq_eq_coords B O; rw [hB] at sB
  have sC := dist_sq_eq_coords C O; rw [hC] at sC
  have sD := dist_sq_eq_coords D O; rw [hD] at sD
  have eB : (B 0 ^ 2 + B 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2) =
      2 * O 0 * (B 0 - A 0) + 2 * O 1 * (B 1 - A 1) := by
    have idB : (B 0 ^ 2 + B 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2) -
        (2 * O 0 * (B 0 - A 0) + 2 * O 1 * (B 1 - A 1)) =
        ((B 0 - O 0) ^ 2 + (B 1 - O 1) ^ 2) - ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2) := by ring
    rw [← sB, ← sA] at idB; linarith
  have eC : (C 0 ^ 2 + C 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2) =
      2 * O 0 * (C 0 - A 0) + 2 * O 1 * (C 1 - A 1) := by
    have idC : (C 0 ^ 2 + C 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2) -
        (2 * O 0 * (C 0 - A 0) + 2 * O 1 * (C 1 - A 1)) =
        ((C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2) - ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2) := by ring
    rw [← sC, ← sA] at idC; linarith
  have eD : (D 0 ^ 2 + D 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2) =
      2 * O 0 * (D 0 - A 0) + 2 * O 1 * (D 1 - A 1) := by
    have idD : (D 0 ^ 2 + D 1 ^ 2) - (A 0 ^ 2 + A 1 ^ 2) -
        (2 * O 0 * (D 0 - A 0) + 2 * O 1 * (D 1 - A 1)) =
        ((D 0 - O 0) ^ 2 + (D 1 - O 1) ^ 2) - ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2) := by ring
    rw [← sD, ← sA] at idD; linarith
  dsimp only
  rw [eB, eC, eD]
  ring

private lemma octFinset_noFourConcyclic : NoFourConcyclic (octFinset : Set ℝ²) := by
  intro T hTsub hTcard hcosph
  rcases hcosph with ⟨O, r, hO⟩
  have hTfin : T.Finite := octFinset.finite_toSet.subset hTsub
  let F : Finset ℝ² := hTfin.toFinset
  have hFcoe : (F : Set ℝ²) = T := hTfin.coe_toFinset
  have hFcard : F.card = 4 := by rw [← Set.ncard_coe_finset, hFcoe, hTcard]
  obtain ⟨p₁, hp₁F⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  let F₁ := F.erase p₁
  have hF₁card : F₁.card = 3 := by rw [Finset.card_erase_of_mem hp₁F, hFcard]
  obtain ⟨p₂, hp₂F₁⟩ := Finset.card_pos.mp (by omega : 0 < F₁.card)
  let F₂ := F₁.erase p₂
  have hF₂card : F₂.card = 2 := by rw [Finset.card_erase_of_mem hp₂F₁, hF₁card]
  obtain ⟨p₃, p₄, hp₃₄, hF₂eq⟩ := Finset.card_eq_two.mp hF₂card
  have hp₂_ne_p₁ : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂F₁).1
  have hp₂F : p₂ ∈ F := (Finset.mem_erase.mp hp₂F₁).2
  have hp₃F₂ : p₃ ∈ F₂ := by rw [hF₂eq]; simp
  have hp₄F₂ : p₄ ∈ F₂ := by rw [hF₂eq]; simp
  have hp₃_ne_p₂ : p₃ ≠ p₂ := (Finset.mem_erase.mp hp₃F₂).1
  have hp₃F₁ : p₃ ∈ F₁ := (Finset.mem_erase.mp hp₃F₂).2
  have hp₃_ne_p₁ : p₃ ≠ p₁ := (Finset.mem_erase.mp hp₃F₁).1
  have hp₃F : p₃ ∈ F := (Finset.mem_erase.mp hp₃F₁).2
  have hp₄_ne_p₂ : p₄ ≠ p₂ := (Finset.mem_erase.mp hp₄F₂).1
  have hp₄F₁ : p₄ ∈ F₁ := (Finset.mem_erase.mp hp₄F₂).2
  have hp₄_ne_p₁ : p₄ ≠ p₁ := (Finset.mem_erase.mp hp₄F₁).1
  have hp₄F : p₄ ∈ F := (Finset.mem_erase.mp hp₄F₁).2
  have hp₁T : p₁ ∈ T := hFcoe ▸ hp₁F
  have hp₂T : p₂ ∈ T := hFcoe ▸ hp₂F
  have hp₃T : p₃ ∈ T := hFcoe ▸ hp₃F
  have hp₄T : p₄ ∈ T := hFcoe ▸ hp₄F
  have mem_oct : ∀ p ∈ T, ∃ i : Fin 6, octPt i = p := by
    intro p hp
    have hpo : p ∈ (octFinset : Set ℝ²) := hTsub hp
    simpa [octFinset] using hpo
  obtain ⟨i₁, rfl⟩ := mem_oct p₁ hp₁T
  obtain ⟨i₂, rfl⟩ := mem_oct p₂ hp₂T
  obtain ⟨i₃, rfl⟩ := mem_oct p₃ hp₃T
  obtain ⟨i₄, rfl⟩ := mem_oct p₄ hp₄T
  have hi12 : i₁ ≠ i₂ := fun h ↦ hp₂_ne_p₁ (congr_arg octPt h.symm)
  have hi13 : i₁ ≠ i₃ := fun h ↦ hp₃_ne_p₁ (congr_arg octPt h.symm)
  have hi14 : i₁ ≠ i₄ := fun h ↦ hp₄_ne_p₁ (congr_arg octPt h.symm)
  have hi23 : i₂ ≠ i₃ := fun h ↦ hp₃_ne_p₂ (congr_arg octPt h.symm)
  have hi24 : i₂ ≠ i₄ := fun h ↦ hp₄_ne_p₂ (congr_arg octPt h.symm)
  have hi34 : i₃ ≠ i₄ := fun h ↦ hp₃₄ (congr_arg octPt h)
  have hZ : ((det4Z (octZ i₁) (octZ i₂) (octZ i₃) (octZ i₄) : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (octZ_det4_ne_zero i₁ i₂ i₃ i₄ hi12 hi13 hi14 hi23 hi24 hi34)
  have hR := det4R_eq_zero_of_eq_dist (hO _ hp₁T) (hO _ hp₂T) (hO _ hp₃T) (hO _ hp₄T)
  dsimp only [det4Z, liftSqZ] at hZ
  push_cast at hZ
  exact hZ hR

private lemma octFinset_inGeneralPosition : InGeneralPosition (octFinset : Set ℝ²) :=
  ⟨octFinset_nonTrilinear, octFinset_noFourConcyclic⟩

private structure OctQuadWitness where
  quad : Finset (Fin 6)
  i1 : Fin 6
  i2 : Fin 6
  i3 : Fin 6
  ox1 : ℤ
  oy1 : ℤ
  j1 : Fin 6
  j2 : Fin 6
  j3 : Fin 6
  ox2 : ℤ
  oy2 : ℤ
  r4 : ℤ

private def octWitness : Fin 15 → OctQuadWitness
  | 0 => ⟨{0, 1, 2, 3}, 2, 0, 1, -33, 22, 0, 1, 3, 33, -22, 1625⟩
  | 1 => ⟨{0, 1, 2, 4}, 0, 2, 4, 9, 1, 1, 2, 4, -5, 1, 50⟩
  | 2 => ⟨{0, 1, 2, 5}, 0, 2, 5, -3, 7, 1, 2, 5, 3, -5, 50⟩
  | 3 => ⟨{0, 1, 3, 4}, 0, 3, 4, -3, 5, 1, 3, 4, 3, -7, 50⟩
  | 4 => ⟨{0, 1, 3, 5}, 0, 3, 5, 5, -1, 1, 3, 5, -9, -1, 50⟩
  | 5 => ⟨{0, 1, 4, 5}, 4, 0, 1, -12, 8, 0, 1, 5, 12, -8, 260⟩
  | 6 => ⟨{0, 2, 3, 4}, 2, 0, 4, 9, 1, 0, 3, 4, -3, 5, 50⟩
  | 7 => ⟨{0, 2, 3, 5}, 2, 0, 5, -3, 7, 0, 3, 5, 5, -1, 50⟩
  | 8 => ⟨{0, 2, 4, 5}, 4, 0, 2, 9, 1, 0, 2, 5, -3, 7, 50⟩
  | 9 => ⟨{0, 3, 4, 5}, 4, 0, 3, -3, 5, 0, 3, 5, 5, -1, 50⟩
  | 10 => ⟨{1, 2, 3, 4}, 2, 1, 4, -5, 1, 1, 3, 4, 3, -7, 50⟩
  | 11 => ⟨{1, 2, 3, 5}, 2, 1, 5, 3, -5, 1, 3, 5, -9, -1, 50⟩
  | 12 => ⟨{1, 2, 4, 5}, 4, 1, 2, -5, 1, 1, 2, 5, 3, -5, 50⟩
  | 13 => ⟨{1, 3, 4, 5}, 4, 1, 3, 3, -7, 1, 3, 5, -9, -1, 50⟩
  | 14 => ⟨{2, 3, 4, 5}, 4, 2, 3, -1, 1, 2, 3, 5, 1, -1, 10⟩

private def onCircle4Bool (m : Fin 6) (ox oy r4 : ℤ) : Bool :=
  (2 * (octZ m).1 - ox) ^ 2 + (2 * (octZ m).2 - oy) ^ 2 == r4

private def octQuadWitnessValid (w : OctQuadWitness) : Bool :=
  decide (w.i1 ∈ w.quad) && decide (w.i2 ∈ w.quad) && decide (w.i3 ∈ w.quad) &&
  decide (w.j1 ∈ w.quad) && decide (w.j2 ∈ w.quad) && decide (w.j3 ∈ w.quad) &&
  (w.i1 != w.i2) && (w.i2 != w.i3) && (w.i1 != w.i3) &&
  (w.j1 != w.j2) && (w.j2 != w.j3) && (w.j1 != w.j3) &&
  (w.i1 != w.j1) && (w.i1 != w.j2) && (w.i1 != w.j3) &&
  onCircle4Bool w.i1 w.ox1 w.oy1 w.r4 &&
  onCircle4Bool w.i2 w.ox1 w.oy1 w.r4 &&
  onCircle4Bool w.i3 w.ox1 w.oy1 w.r4 &&
  onCircle4Bool w.j1 w.ox2 w.oy2 w.r4 &&
  onCircle4Bool w.j2 w.ox2 w.oy2 w.r4 &&
  onCircle4Bool w.j3 w.ox2 w.oy2 w.r4

private lemma octWitness_all_valid : ∀ k : Fin 15, octQuadWitnessValid (octWitness k) = true := by
  decide

private lemma octWitness_covers :
    ∀ I ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      ∃ k : Fin 15, (octWitness k).quad = I := by
  decide

private lemma dist_octPt_of_onCircle4Bool {m : Fin 6} {ox oy r4 : ℤ}
    (hb : onCircle4Bool m ox oy r4 = true) :
    dist (octPt m) (WithLp.toLp 2 ![(ox : ℝ) / 2, (oy : ℝ) / 2]) =
      Real.sqrt ((r4 : ℝ) / 4) := by
  have hz : (2 * (octZ m).1 - ox) ^ 2 + (2 * (octZ m).2 - oy) ^ 2 = r4 := by
    simpa [onCircle4Bool] using hb
  have hr : ((2 * (octZ m).1 - ox : ℤ) : ℝ) ^ 2 + ((2 * (octZ m).2 - oy : ℤ) : ℝ) ^ 2 = (r4 : ℝ) := by
    exact_mod_cast hz
  push_cast at hr
  let O : ℝ² := WithLp.toLp 2 ![(ox : ℝ) / 2, (oy : ℝ) / 2]
  have hO0 : O 0 = (ox : ℝ) / 2 := rfl
  have hO1 : O 1 = (oy : ℝ) / 2 := rfl
  have hdsq : dist (octPt m) O ^ 2 = (r4 : ℝ) / 4 := by
    rw [dist_sq_eq_coords, octPt_zero, octPt_one, hO0, hO1]
    have hmul : 4 * (((octZ m).1 : ℝ) - (ox : ℝ) / 2) ^ 2 +
        4 * (((octZ m).2 : ℝ) - (oy : ℝ) / 2) ^ 2 =
        (2 * ((octZ m).1 : ℝ) - (ox : ℝ)) ^ 2 +
        (2 * ((octZ m).2 : ℝ) - (oy : ℝ)) ^ 2 := by ring
    linarith
  rw [← Real.sqrt_sq dist_nonneg, hdsq]

private lemma card_triple_octPt {a b c : Fin 6} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ({octPt a, octPt b, octPt c} : Finset ℝ²).card = 3 := by
  have h1 : octPt a ∉ ({octPt b, octPt c} : Finset ℝ²) := by
    simp [octPt_injective.eq_iff, hab, hac]
  have h2 : octPt b ∉ ({octPt c} : Finset ℝ²) := by
    simp [octPt_injective.eq_iff, hbc]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

private lemma octFinset_no_good_four (Y : Finset ℝ²) (hYsub : Y ⊆ octFinset) (hYcard : Y.card = 4) :
    ¬ HasDistinctCircumradii Y := by
  classical
  intro hgood
  let I : Finset (Fin 6) := Finset.univ.filter (fun i ↦ octPt i ∈ Y)
  have hIimg : I.image octPt = Y := by
    ext p
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hip⟩ ↦ hip ▸ hi, fun hp ↦ ?_⟩
    rcases Finset.mem_image.mp (hYsub hp) with ⟨i, _, rfl⟩
    exact ⟨i, hp, rfl⟩
  have hIcard : I.card = 4 := by
    have h := congr_arg Finset.card hIimg
    rwa [Finset.card_image_of_injective _ octPt_injective, hYcard] at h
  have hImem : I ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩
  obtain ⟨k, hk⟩ := octWitness_covers I hImem
  let w := octWitness k
  have hval : octQuadWitnessValid w = true := octWitness_all_valid k
  simp only [octQuadWitnessValid, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi1, hi2⟩, hi3⟩, hj1⟩, hj2⟩, hj3⟩,
    hi12⟩, hi23⟩, hi13⟩, hj12⟩, hj23⟩, hj13⟩, hdiff1⟩, hdiff2⟩, hdiff3⟩,
    hc1⟩, hc2⟩, hc3⟩, hd1⟩, hd2⟩, hd3⟩
  have memY_of_quad : ∀ m ∈ w.quad, octPt m ∈ Y := by
    intro m hm
    have hmI : m ∈ I := by simpa [w, hk] using hm
    exact (Finset.mem_filter.mp hmI).2
  let T : Finset ℝ² := {octPt w.i1, octPt w.i2, octPt w.i3}
  let T' : Finset ℝ² := {octPt w.j1, octPt w.j2, octPt w.j3}
  have hTY : T ⊆ Y := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact memY_of_quad w.i1 hi1
    · exact memY_of_quad w.i2 hi2
    · exact memY_of_quad w.i3 hi3
  have hT'Y : T' ⊆ Y := by
    intro p hp
    simp only [T', Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact memY_of_quad w.j1 hj1
    · exact memY_of_quad w.j2 hj2
    · exact memY_of_quad w.j3 hj3
  have hT3 : T.card = 3 := card_triple_octPt hi12 hi23 hi13
  have hT'3 : T'.card = 3 := card_triple_octPt hj12 hj23 hj13
  have hTT' : T ≠ T' := by
    intro heq
    have hm : octPt w.i1 ∈ T' := heq ▸ (by simp [T])
    simp only [T', Finset.mem_insert, Finset.mem_singleton, octPt_injective.eq_iff] at hm
    rcases hm with h | h | h
    · exact hdiff1 h
    · exact hdiff2 h
    · exact hdiff3 h
  let rad : ℝ := Real.sqrt ((w.r4 : ℝ) / 4)
  have hTr : OnCircleOfRadius T rad := by
    refine ⟨WithLp.toLp 2 ![(w.ox1 : ℝ) / 2, (w.oy1 : ℝ) / 2], fun p hp ↦ ?_⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact dist_octPt_of_onCircle4Bool hc1
    · exact dist_octPt_of_onCircle4Bool hc2
    · exact dist_octPt_of_onCircle4Bool hc3
  have hT'r : OnCircleOfRadius T' rad := by
    refine ⟨WithLp.toLp 2 ![(w.ox2 : ℝ) / 2, (w.oy2 : ℝ) / 2], fun p hp ↦ ?_⟩
    simp only [T', Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact dist_octPt_of_onCircle4Bool hd1
    · exact dist_octPt_of_onCircle4Bool hd2
    · exact dist_octPt_of_onCircle4Bool hd3
  exact hgood T hTY T' hT'Y hT3 hT'3 hTT' rad hTr hT'r

private lemma inGeneralPosition_mono {A B : Set ℝ²} (hAB : A ⊆ B) (hB : InGeneralPosition B) :
    InGeneralPosition A := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    exact hB.1 (hAB hx) (hAB hy) (hAB hz) hxy hyz hxz
  · intro T hTA hT4
    exact hB.2 T (hTA.trans hAB) hT4

/-- Six antipodal integer points `{(2, 3), (-2, -3), (1, 1), (-1, -1), (1, 0), (-1, 0)}` on `x² + x y - y² = 1` in general position show `7 ≤ n 4`. -/
theorem n_four_ge_seven : 7 ≤ n 4 := by
  unfold n
  apply le_csInf ⟨9, nine_good⟩
  intro m hm
  by_contra hlt
  have hm6 : m ≤ octFinset.card := by rw [octFinset_card]; omega
  have hpos : 0 < (octFinset.powersetCard m).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hm6
  obtain ⟨X₀, hX₀mem⟩ := Finset.card_pos.mp hpos
  obtain ⟨hX₀sub, hX₀card⟩ := Finset.mem_powersetCard.mp hX₀mem
  have hX₀gp : InGeneralPosition (X₀ : Set ℝ²) :=
    inGeneralPosition_mono (Finset.coe_subset.mpr hX₀sub) octFinset_inGeneralPosition
  obtain ⟨Y, hYX₀, hY4, hYgood⟩ := hm X₀ hX₀card hX₀gp
  exact octFinset_no_good_four Y (hYX₀.trans hX₀sub) hY4 hYgood

/-- Combined machine-checked analytical bounds `7 ≤ n 4 ∧ n 4 ≤ 9`. -/
theorem seven_le_n_four_and_n_four_le_nine : 7 ≤ n 4 ∧ n 4 ≤ 9 :=
  ⟨n_four_ge_seven, erdos_827.variants.n_four_le⟩

end Erdos827

end
