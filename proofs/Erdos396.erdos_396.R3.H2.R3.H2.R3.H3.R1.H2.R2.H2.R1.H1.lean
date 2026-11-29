import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.H1 := by
  classical
  intro k B A s T U hA hB hnotA hAT
  let badP : ℕ → ℕ → Finset ℕ := fun i p =>
    (Finset.range T).filter (fun u => p ^ (s + 2) ∣ A * (u + 1) - 1 - i)
  let badI : ℕ → Finset ℕ := fun i =>
    ((Finset.Ioc B U).filter Nat.Prime).biUnion (badP i)
  let bad : Finset ℕ := (Finset.range (k + 1)).biUnion badI
  have htele : ∀ M B₀ : ℕ, 0 < B₀ → ∀ n : ℕ,
      (∑ p ∈ Finset.Ioc B₀ (B₀ + n), M / (p * (p - 1))) + M / (B₀ + n) ≤ M / B₀ := by
    intro M B₀ hB₀ n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : Finset.Ioc B₀ (B₀ + (n + 1)) = insert (B₀ + n + 1) (Finset.Ioc B₀ (B₀ + n)) := by
        ext x
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnot : B₀ + n + 1 ∉ Finset.Ioc B₀ (B₀ + n) := by
        simp only [Finset.mem_Ioc]; omega
      rw [hsub, Finset.sum_insert hnot]
      set p := B₀ + n + 1
      have hp1 : p - 1 = B₀ + n := by omega
      have hstep : M / (p * (p - 1)) + M / p ≤ M / (B₀ + n) := by
        have h1 : M / (p * (p - 1)) * (p * (p - 1)) ≤ M := Nat.div_mul_le_self M _
        have h2 : M / p * p ≤ M := Nat.div_mul_le_self M p
        have hp_pos : 0 < p := by omega
        have hp1_pos : 0 < p - 1 := by omega
        have h3 : p * ((M / (p * (p - 1)) + M / p) * (p - 1)) ≤ p * M := by
          calc p * ((M / (p * (p - 1)) + M / p) * (p - 1))
              = M / (p * (p - 1)) * (p * (p - 1)) + (p - 1) * (M / p * p) := by ring
            _ ≤ M + (p - 1) * M := Nat.add_le_add h1 (Nat.mul_le_mul_left (p - 1) h2)
            _ = (1 + (p - 1)) * M := by ring
            _ = p * M := by rw [show 1 + (p - 1) = p by omega]
        have h4 : (M / (p * (p - 1)) + M / p) * (p - 1) ≤ M :=
          Nat.le_of_mul_le_mul_left h3 hp_pos
        rw [← hp1]
        exact (Nat.le_div_iff_mul_le hp1_pos).mpr h4
      have hpeq : B₀ + (n + 1) = p := by omega
      rw [hpeq]
      omega
  have hbadP_card : ∀ i ≤ k, ∀ p ∈ (Finset.Ioc B U).filter Nat.Prime,
      (badP i p).card ≤ T / p ^ (s + 2) + 1 := by
    intro i hi p hp
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hBp, _⟩ := Finset.mem_Ioc.mp hpI
    set q := p ^ (s + 2)
    have hqpos : 0 < q := pow_pos hpP.pos _
    have hcop : Nat.Coprime q A :=
      Nat.Coprime.pow_left (s + 2) (hpP.coprime_iff_not_dvd.mpr (hnotA p hpP hBp))
    have hmaps : Set.MapsTo (fun u => u / q) (badP i p : Set ℕ) (Finset.range (T / q + 1) : Set ℕ) := by
      intro u hu
      have huT : u < T := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right huT.le))
    have hinj : Set.InjOn (fun u => u / q) (badP i p : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ hdiv
      have hd1 : q ∣ A * (u₁ + 1) - 1 - i := (Finset.mem_filter.mp hu₁).2
      have hd2 : q ∣ A * (u₂ + 1) - 1 - i := (Finset.mem_filter.mp hu₂).2
      have haux : ∀ a b : ℕ, a ≤ b → a / q = b / q →
          q ∣ A * (a + 1) - 1 - i → q ∣ A * (b + 1) - 1 - i → a = b := by
        intro a b hab hqab hda hdb
        have hsub_eq : (A * (b + 1) - 1 - i) - (A * (a + 1) - 1 - i) = A * (b - a) := by
          have h1 : 1 + i ≤ A * (a + 1) := by nlinarith
          have h2 : A * (a + 1) ≤ A * (b + 1) := Nat.mul_le_mul_left A (by omega)
          have h3 : A * (b + 1) - A * (a + 1) = A * (b - a) := by
            rw [← Nat.mul_sub_left_distrib]; congr 1; omega
          omega
        have hd_mul : q ∣ A * (b - a) := by
          rw [← hsub_eq]
          exact Nat.dvd_sub hdb hda
        have hd_ba : q ∣ b - a := hcop.dvd_of_dvd_mul_left hd_mul
        have hlt_q : b - a < q := by
          have h1 := Nat.div_add_mod a q
          have h2 := Nat.div_add_mod b q
          have h3 := Nat.mod_lt b hqpos
          rw [hqab] at h1
          omega
        have hba0 : b - a = 0 := by
          by_contra hne
          have := Nat.le_of_dvd (by omega) hd_ba
          omega
        omega
      rcases le_total u₁ u₂ with hle | hle
      · exact haux u₁ u₂ hle hdiv hd1 hd2
      · exact (haux u₂ u₁ hle hdiv.symm hd2 hd1).symm
    have hle := Finset.card_le_card_of_injOn (fun u => u / q) hmaps hinj
    simpa using hle
  have hbadI_card : ∀ i ≤ k, (badI i).card ≤ T / B ^ s / B + (U - B) := by
    intro i hi
    have h1 : (badI i).card ≤ ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime, (badP i p).card :=
      Finset.card_biUnion_le
    have h2 : ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime, (badP i p).card ≤
        ∑ p ∈ Finset.Ioc B U, (T / p ^ (s + 2) + 1) := by
      calc ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime, (badP i p).card
          ≤ ∑ p ∈ (Finset.Ioc B U).filter Nat.Prime, (T / p ^ (s + 2) + 1) :=
            Finset.sum_le_sum (fun p hp => hbadP_card i hi p hp)
        _ ≤ ∑ p ∈ Finset.Ioc B U, (T / p ^ (s + 2) + 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ioc] at h2
    have hsum_le : ∑ p ∈ Finset.Ioc B U, T / p ^ (s + 2) ≤ T / B ^ s / B := by
      have hterm : ∀ p ∈ Finset.Ioc B U, T / p ^ (s + 2) ≤ (T / B ^ s) / (p * (p - 1)) := by
        intro p hp
        have hBp : B < p := (Finset.mem_Ioc.mp hp).1
        have hmul_le : B ^ s * (p * (p - 1)) ≤ p ^ (s + 2) := by
          have hps : B ^ s ≤ p ^ s := Nat.pow_le_pow_left hBp.le s
          have hp2 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
          have hpow : p ^ (s + 2) = p ^ s * (p * p) := by rw [pow_add, pow_two]
          rw [hpow]
          exact Nat.mul_le_mul hps hp2
        have hpos : 0 < B ^ s * (p * (p - 1)) := by
          have : 0 < B ^ s := pow_pos hB s
          have : 0 < p * (p - 1) := Nat.mul_pos (by omega) (by omega)
          exact Nat.mul_pos ‹_› ‹_›
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_left hmul_le hpos
      have hle_sum : ∑ p ∈ Finset.Ioc B U, T / p ^ (s + 2) ≤
          ∑ p ∈ Finset.Ioc B U, (T / B ^ s) / (p * (p - 1)) := Finset.sum_le_sum hterm
      by_cases hBU : U ≤ B
      · have hempty : Finset.Ioc B U = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        exact Nat.zero_le _
      · have hUeq : U = B + (U - B) := by omega
        have ht := htele (T / B ^ s) B hB (U - B)
        rw [← hUeq] at ht
        exact le_trans hle_sum (le_trans (Nat.le_add_right _ _) ht)
    omega
  refine ⟨bad, ?_, ?_⟩
  · calc bad.card ≤ ∑ i ∈ Finset.range (k + 1), (badI i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B ^ s / B + (U - B)) :=
          Finset.sum_le_sum (fun i hi => hbadI_card i (by have := Finset.mem_range.mp hi; omega))
      _ = (k + 1) * (T / B ^ s / B + (U - B)) := by simp
  · intro u huT hubad i hi p hpP hBp hdvd
    have hval_pos : 0 < A * (u + 1) - 1 - i := by
      have h1 : A ≤ A * (u + 1) := Nat.le_mul_of_pos_right A (by omega)
      omega
    have hval_lt : A * (u + 1) - 1 - i < (U + 1) ^ (s + 2) := by
      have h1 : A * (u + 1) ≤ A * T := Nat.mul_le_mul_left A (by omega)
      omega
    have hp_le_U : p ≤ U := by
      by_contra hgt
      have h1 : (U + 1) ^ (s + 2) ≤ p ^ (s + 2) := Nat.pow_le_pow_left (by omega) (s + 2)
      have h2 : p ^ (s + 2) ≤ A * (u + 1) - 1 - i := Nat.le_of_dvd hval_pos hdvd
      omega
    apply hubad
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hp_le_U⟩, hpP⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr huT, hdvd⟩
