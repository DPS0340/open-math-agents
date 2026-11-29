import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

/-!
# Sharp `2 * r ^ 2 < q` Drop, Double-Exponential Tail Bound, and Strict Chain Descent for `R2.H2.R3.H1.R1.H2.R2.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H2` (bounding the length of nested
branching-edge chains `l` above the odd core `c` with quadratic drop `f.2 ^ 2 ≤ e.2`).

We isolate three independent proved invariants and the refined chain-length bound:
1. `H1`: Sharp even-shift square drop (`2 * r ^ 2 < q ∧ 29 ≤ q`) at every branching edge in `l`.
2. `H2`: Double-exponential iterated drop (`e₁.2 ^ (2 ^ (l.length - 1)) ≤ e₀.2`) from chain head to tail.
3. `H3`: Strict child-coordinate descent (`l.IsChain (fun e f => f.2 < e.2)`) and duplicate-freeness (`l.Nodup`).
4. `H4`: Refined nested-chain length bound carrying all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1

open scoped Classical

/-- Sharp even-shift drop: distinct odd prime divisors `r < s` of `1 + q` satisfy `2 * r ^ 2 < q` and `29 ≤ q`. -/
def H1 : Prop :=
  ∀ q r s : ℕ, q.Prime → r.Prime → s.Prime → 3 ≤ q → 3 ≤ r → r < s →
    r ∣ 1 + q → s ∣ 1 + q → 2 * r ^ 2 < q ∧ 29 ≤ q

/-- Double-exponential domination along any quadratic-drop list of pairs (`f.2 ^ 2 ≤ e.2`). -/
def H2 : Prop :=
  ∀ (l : List (ℕ × ℕ)) (e₀ e₁ : ℕ × ℕ),
    l.IsChain (fun e f => f.2 ^ 2 ≤ e.2) →
    l.head? = some e₀ → l.getLast? = some e₁ →
    e₁.2 ^ (2 ^ (l.length - 1)) ≤ e₀.2

/-- Any quadratic-drop chain on entries with `2 ≤ e.2` is strictly decreasing in `Prod.snd` and duplicate-free. -/
def H3 : Prop :=
  ∀ l : List (ℕ × ℕ), (∀ e ∈ l, 2 ≤ e.2) →
    l.IsChain (fun e f => f.2 ^ 2 ≤ e.2) →
    l.IsChain (fun e f => f.2 < e.2) ∧ l.Nodup

/-- Uniform nested-chain length bound refined with `2 * r ^ 2 < q`, double-exponential drop, and strict descent. -/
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
      ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e ∈ high) →
        l.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2 ^ 2 ≤ e.2) →
        (∀ e ∈ l, 2 * e.2 ^ 2 < e.1 ∧ 29 ≤ e.1) →
        (∀ e₀ e₁, l.head? = some e₀ → l.getLast? = some e₁ → e₁.2 ^ (2 ^ (l.length - 1)) ≤ e₀.2) →
        l.IsChain (fun e f => f.2 < e.2) → l.Nodup →
        l.length ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨B, hB⟩ := h4 c hc hpow
  refine ⟨B, fun a S ha hS4 hSsub hpS hbal l hlhigh hchain => ?_⟩
  have hquad : l.IsChain (fun e f => f.2 ^ 2 ≤ e.2) := hchain.imp (fun _ _ h => h.2)
  have hge2 : ∀ e ∈ l, 2 ≤ e.2 := by
    intro e he
    have hmark := (Finset.mem_filter.mp (hlhigh e he)).1
    obtain ⟨_, hsm⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.fibre_mem hmark
    have hrS := (Finset.mem_filter.mp (Finset.mem_filter.mp hsm).1).1
    have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
    omega
  have hdrop : ∀ e ∈ l, 2 * e.2 ^ 2 < e.1 ∧ 29 ≤ e.1 := by
    intro e he
    have hmark := (Finset.mem_filter.mp (hlhigh e he)).1
    obtain ⟨hqS, hsm⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.fibre_mem hmark
    obtain ⟨hch, s, hs, hlt⟩ := Finset.mem_filter.mp hsm
    obtain ⟨hrS, hrd⟩ := Finset.mem_filter.mp hch
    obtain ⟨hsS, hsd⟩ := Finset.mem_filter.mp hs
    exact h1 e.1 e.2 s (hpS e.1 hqS).1 (hpS e.2 hrS).1 (hpS s hsS).1
      (Finset.mem_Icc.mp (hSsub hqS)).1 (Finset.mem_Icc.mp (hSsub hrS)).1 hlt hrd hsd
  have hiter : ∀ e₀ e₁, l.head? = some e₀ → l.getLast? = some e₁ →
      e₁.2 ^ (2 ^ (l.length - 1)) ≤ e₀.2 := fun e₀ e₁ hh hl => h2 l e₀ e₁ hquad hh hl
  obtain ⟨hstrict, hnodup⟩ := h3 l hge2 hquad
  exact hB a S ha hS4 hSsub hpS hbal l hlhigh hchain hdrop hiter hstrict hnodup

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1
