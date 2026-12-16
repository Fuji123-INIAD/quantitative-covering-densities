import CoveringTheory.PrimeDensity
import CoveringTheory.FamilyLimit
import CoveringTheory.ProductFour

namespace CoveringTheory
open Filter Topology

variable {p n q : ℕ} [NeZero p]

theorem prime_radius (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 1 ≤ q) (hn : 1 ≤ n)
    {ε : ℝ} (he : 0 < ε) (hlt : ε < 2 / ((p:ℝ) * primeC p * n + (2*p-2))) :
    rowLength (primeRow p (p*n)) ≤ radius p q ε := by
  obtain ⟨hs,ha,hr⟩ := primeKer_admissible hp3 (hp3.trans (Nat.le_mul_of_pos_right p hn))
  exact radius_test (by omega) he (K := primeKer p (p*n)) (J := ⊥)
    ⟨hs,ha,hr.trans_le hq⟩ saturated_bot (freq_bot p)
    (fun _ h hn => single_min h hn) (hlt.trans_le (prime_density hp hp3 hn))

theorem prime_liminf (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 1 ≤ q) :
    2 * Real.sqrt 2 / primeC p ≤ liminf (fun ε => ε * radius p q ε) (𝓝[>] 0) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0:ℝ) < p := by linarith
  have hc := primeC_pos p
  have heq : 2 * Real.sqrt 2 / primeC p =
      Real.sqrt 2 * p * 2 / ((p:ℝ) * primeC p) := by field_simp; ring
  rw [heq]
  apply family_liminf (N := 2*(p:ℝ)-2) (b := Real.sqrt 2)
    (by omega) (by positivity) (by linarith) (by norm_num) (by positivity)
  intro n hn ε he hlt
  refine le_trans ?_ (prime_radius hp hp3 hq hn he hlt)
  simpa only [Nat.cast_mul,mul_assoc] using primeRow_linear hp3 (p*n)

theorem product_prime_liminf {l : ℕ} [NeZero l] [NeZero (p*l)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : p*l+2-p-l ≤ q) :
    1 / Real.sqrt l * (2 * Real.sqrt 2 / primeC p) ≤
      liminf (fun ε => ε * radius (p*l) q ε) (𝓝[>] 0) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0:ℝ) < p := by linarith
  have hc := primeC_pos p
  have hl := NeZero.pos l
  have hk : 2 ≤ p*l := le_trans (by omega : 2 ≤ p) (Nat.le_mul_of_pos_right p hl)
  have heq : 1 / Real.sqrt l * (2 * Real.sqrt 2 / primeC p) =
      Real.sqrt 2 * p / Real.sqrt l * 2 / ((p:ℝ) * primeC p) := by field_simp; ring
  rw [heq]
  apply family_liminf (N := 2*(p:ℝ)-2) (b := Real.sqrt 2 / Real.sqrt l)
    hk (by positivity) (by linarith) (by norm_num) (by positivity)
  intro n hn ε he hlt
  obtain ⟨hs,ha,hr⟩ := primeKer_admissible hp3 (hp3.trans (Nat.le_mul_of_pos_right p hn))
  refine le_trans ?_ (product_test hp3 hq hs ha hr (D := rowLength (primeRow p (p*n))) he
    (fun _ h hn => single_min h hn) (hlt.trans_le (prime_density hp hp3 hn)))
  rw [div_mul_eq_mul_div,← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_mul,mul_assoc] using primeRow_linear hp3 (p*n)

theorem product_prime_theta {l : ℕ} [NeZero l] [NeZero (p*l)] (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : p*l+2-p-l ≤ q) :
    Asymptotics.IsTheta (𝓝[>] 0) (radius (p*l) q) (fun ε => ε⁻¹) := by
  have hl := NeZero.pos l
  have hc := primeC_pos p
  have hk : 2 ≤ p*l := le_trans (by omega : 2 ≤ p) (Nat.le_mul_of_pos_right p hl)
  exact radius_theta_of_pos hk (lt_of_lt_of_le (by positivity) (product_prime_liminf hp hp3 hq))

end CoveringTheory
