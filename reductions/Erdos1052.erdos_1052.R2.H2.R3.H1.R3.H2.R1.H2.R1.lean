import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1

/-!
# Seed-Order Lock, Sharp `29 ≤ p` Branching Threshold, and Odd-Part Floor for `R2.H2.R3.H1.R3.H2.R1.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R1.H2` (bounding the number of branching
vertices `2 ≤ deg_S^+(p)` in the descendant tree of a seed prime `r ∣ 2 ^ a + 1`).

Any vertex `p ∈ S` with at least two distinct odd prime children `q₁ < q₂` dividing `1 + p`
satisfies `2 * 3 * 5 = 30 ≤ 2 * q₁ * q₂ ≤ 1 + p`, hence the sharp floor `29 ≤ p` and `15 ≤ ordCompl[2] (1 + p)`.
We isolate:
1. `H1`: 2-adic seed order lock on root `r` (`2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7`).
2. `H2`: Sharp branching threshold (`30 ≤ 1 + p`, `29 ≤ p`, and two children with `2 * q₁ * q₂ ≤ 1 + p`).
3. `H3`: Tree-root dominance (`p ≤ r`) and non-Mersenne odd-part floor (`15 ≤ ordCompl[2] (1 + p)`).
4. `H4`: Refined branching-vertex count bound carrying all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H2_R1

open scoped Classical BigOperators

/-- Every odd prime `r ∣ 2 ^ a + 1` (`1 ≤ a`) satisfies `2 ^ (v_2(a) + 1) ∣ r - 1` and `r % 8 ≠ 7`. -/
def H1 : Prop :=
  ∀ a r : ℕ, 1 ≤ a → r.Prime → 3 ≤ r → r ∣ 2 ^ a + 1 →
    2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7

/-- Sharp threshold `29 ≤ p` and `2 * q₁ * q₂ ≤ 1 + p` for any odd prime with at least two odd prime children. -/
def H2 : Prop :=
  ∀ (p : ℕ) (T : Finset ℕ), p.Prime → 3 ≤ p →
    (∀ q ∈ T, q.Prime ∧ 3 ≤ q ∧ q ∣ 1 + p) → 2 ≤ T.card →
    30 ≤ 1 + p ∧ 29 ≤ p ∧ ∃ q₁ ∈ T, ∃ q₂ ∈ T, q₁ < q₂ ∧ 2 * q₁ * q₂ ≤ 1 + p

/-- Tree-root dominance `p ≤ r` and odd-part floor `15 ≤ ordCompl[2] (1 + p)` at any branching vertex. -/
def H3 : Prop :=
  ∀ (S : Finset ℕ) (r p : ℕ) (T : Finset ℕ),
    Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1 + x) r p →
    (∀ q ∈ T, q.Prime ∧ 3 ≤ q ∧ q ∣ 1 + p) → 2 ≤ T.card →
    p ≤ r ∧ 15 ≤ ordCompl[2] (1 + p) ∧ ordCompl[2] (1 + p) ≠ 1

/-- Uniform branching-vertex count refined with root 2-adic lock, `29 ≤ p`, and odd-part floor. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 → r % 8 ≠ 7 →
        (S.filter (fun p => reaches r p ∧ p ≤ r ∧ 2 ≤ (S.filter (fun q => q ∣ 1 + p)).card ∧
          29 ≤ p ∧ 15 ≤ ordCompl[2] (1 + p) ∧ ordCompl[2] (1 + p) ≠ 1 ∧
          ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ∣ 1 + p ∧ q₂ ∣ 1 + p ∧ q₁ < q₂ ∧ 2 * q₁ * q₂ ≤ 1 + p)).card ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨B, hB⟩ := h4 c hc hpow
  refine ⟨B, fun a S ha hS4 hSsub hpS hbal r hrS hrseed => ?_⟩
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
  have hrp := (hpS r hrS).1
  have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
  obtain ⟨hord, hr8⟩ := h1 a r (by omega) hrp hr3 hrseed
  have hsub :
      S.filter (fun p => reaches r p ∧ 2 ≤ (S.filter (fun q => q ∣ 1 + p)).card) ⊆
      S.filter (fun p => reaches r p ∧ p ≤ r ∧ 2 ≤ (S.filter (fun q => q ∣ 1 + p)).card ∧
        29 ≤ p ∧ 15 ≤ ordCompl[2] (1 + p) ∧ ordCompl[2] (1 + p) ≠ 1 ∧
        ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ∣ 1 + p ∧ q₂ ∣ 1 + p ∧ q₁ < q₂ ∧ 2 * q₁ * q₂ ≤ 1 + p) := by
    intro p hp
    obtain ⟨hp_mem, hrp_reach, hdeg⟩ := Finset.mem_filter.mp hp
    have hpp := (hpS p hp_mem).1
    have hp3 := (Finset.mem_Icc.mp (hSsub hp_mem)).1
    let T := S.filter (fun q => q ∣ 1 + p)
    have hTall : ∀ q ∈ T, q.Prime ∧ 3 ≤ q ∧ q ∣ 1 + p := by
      intro q hq
      obtain ⟨hqS, hqd⟩ := Finset.mem_filter.mp hq
      exact ⟨(hpS q hqS).1, (Finset.mem_Icc.mp (hSsub hqS)).1, hqd⟩
    obtain ⟨_, hp29, q₁, hq₁T, q₂, hq₂T, hlt, h2q12⟩ := h2 p T hpp hp3 hTall hdeg
    obtain ⟨hpr, h15, hne1⟩ := h3 S r p T hrp_reach hTall hdeg
    obtain ⟨hq₁S, hq₁d⟩ := Finset.mem_filter.mp hq₁T
    obtain ⟨hq₂S, hq₂d⟩ := Finset.mem_filter.mp hq₂T
    exact Finset.mem_filter.mpr
      ⟨hp_mem, hrp_reach, hpr, hdeg, hp29, h15, hne1, q₁, hq₁S, q₂, hq₂S, hq₁d, hq₂d, hlt, h2q12⟩
  exact (Finset.card_le_card hsub).trans (hB a S ha hS4 hSsub hpS hbal r hrS hrseed hord hr8)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H2_R1
