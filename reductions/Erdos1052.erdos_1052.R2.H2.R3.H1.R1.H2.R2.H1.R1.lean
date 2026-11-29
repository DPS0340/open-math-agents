import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

/-!
# Sharp `2 * r ^ 2 < q` Drop, Unique-Parent Injectivity, and Core-Coprimality for `R2.H2.R3.H1.R1.H2.R2.H1`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H1` (bounding antichains `A ⊆ high`
of incomparable branching edges `(q, r)` above the odd core `c`).

We isolate three independent proved structural/number-theoretic invariants and the refined antichain bound:
1. `H1`: Sharp even-shift square drop (`2 * r * s ≤ 1 + q ∧ 2 * r ^ 2 < q` for distinct odd prime divisors `r < s` of `1 + q`).
2. `H2`: Second-component injectivity on `high` (`∀ e ∈ high, ∀ f ∈ high, e.2 = f.2 → e.1 = f.1`) from unitary balance.
3. `H3`: Core coprimality and sharp floors (`¬ e.2 ∣ c ∧ 3 ≤ e.2 ∧ 29 ≤ e.1 ∧ 2 * e.2 < e.1`).
4. `H4`: Refined antichain cardinality bound carrying all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1

open scoped Classical

/-- Sharp even-shift product bound: distinct odd prime divisors `r < s` of `1 + q` satisfy `2 * r * s ≤ 1 + q` and `2 * r ^ 2 < q`. -/
def H1 : Prop :=
  ∀ q r s : ℕ, q.Prime → r.Prime → s.Prime → 3 ≤ q → 3 ≤ r → r < s →
    r ∣ 1 + q → s ∣ 1 + q → 2 * r * s ≤ 1 + q ∧ 2 * r ^ 2 < q

/-- Unique-parent injectivity: every branching edge above `c` is uniquely determined by its child prime `e.2`. -/
def H2 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ r ∈ S, r ∣ 1 + q₁ → r ∣ 1 + q₂ → q₁ = q₂

/-- Core coprimality and sharp lower floors for branching edges `c < r < s` dividing `1 + q`. -/
def H3 : Prop :=
  ∀ c q r s : ℕ, 0 < c → q.Prime → r.Prime → s.Prime → 3 ≤ q → 3 ≤ r →
    c < r → r < s → r ∣ 1 + q → s ∣ 1 + q →
    ¬ r ∣ c ∧ 29 ≤ q ∧ 2 * r < q

/-- Uniform antichain bound for `high` refined with `2 * r ^ 2 < q`, child injectivity, and core coprimality. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1 + q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ A : Finset (ℕ × ℕ), A ⊆ high →
        (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Relation.ReflTransGen edge e.2 f.1) →
        (∀ e ∈ A, 2 * e.2 ^ 2 < e.1 ∧ ¬ e.2 ∣ c ∧ 29 ≤ e.1 ∧ 2 * e.2 < e.1) →
        (∀ e ∈ A, ∀ f ∈ A, e.2 = f.2 → e = f) →
        A.card ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨B, hB⟩ := h4 c hc hpow
  refine ⟨B, fun a S ha hS4 hSsub hpS hbal A hAsub hanti => ?_⟩
  have hdata : ∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S ∧ c < e.2 ∧ e.2 ∣ 1 + e.1 ∧ ∃ s ∈ S, s ∣ 1 + e.1 ∧ e.2 < s := by
    intro e he
    obtain ⟨hmark, hcr⟩ := Finset.mem_filter.mp (hAsub he)
    obtain ⟨hqS, hsm⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.fibre_mem hmark
    obtain ⟨hch, s, hs, hlt⟩ := Finset.mem_filter.mp hsm
    obtain ⟨hrS, hrd⟩ := Finset.mem_filter.mp hch
    obtain ⟨hsS, hsd⟩ := Finset.mem_filter.mp hs
    exact ⟨hqS, hrS, hcr, hrd, s, hsS, hsd, hlt⟩
  have hgeom : ∀ e ∈ A, 2 * e.2 ^ 2 < e.1 ∧ ¬ e.2 ∣ c ∧ 29 ≤ e.1 ∧ 2 * e.2 < e.1 := by
    intro e he
    obtain ⟨hqS, hrS, hcr, hrd, s, hsS, hsd, hlt⟩ := hdata e he
    have hqp := (hpS e.1 hqS).1
    have hrp := (hpS e.2 hrS).1
    have hsp := (hpS s hsS).1
    have hq3 := (Finset.mem_Icc.mp (hSsub hqS)).1
    have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
    have h2sq := (h1 e.1 e.2 s hqp hrp hsp hq3 hr3 hlt hrd hsd).2
    obtain ⟨hnd, h29, h2r⟩ := h3 c e.1 e.2 s hc.pos hqp hrp hsp hq3 hr3 hcr hlt hrd hsd
    exact ⟨h2sq, hnd, h29, h2r⟩
  have hinj : ∀ e ∈ A, ∀ f ∈ A, e.2 = f.2 → e = f := by
    intro e he f hf heq
    obtain ⟨hq1, hr1, _, hd1, _⟩ := hdata e he
    obtain ⟨hq2, _, _, hd2, _⟩ := hdata f hf
    have hfst := h2 c a S hc ha hSsub hpS hbal e.1 hq1 f.1 hq2 e.2 hr1 hd1 (heq ▸ hd2)
    exact Prod.ext hfst heq
  exact hB a S ha hS4 hSsub hpS hbal A hAsub hanti hgeom hinj

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1
