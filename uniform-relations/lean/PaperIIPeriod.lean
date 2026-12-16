module

public import PaperIIGlobal

@[expose] public section

/-!
# The remaining return probability has a short period

Fix the actual prefix, including all prime factors already removed.
Holding the prefix fixed, the remaining success probability as a function
of the next exponent has period p^(e+1). This sums over all allowed
future paths before combining the primes.
-/
namespace PaperII.Columns
open Finset Paths
open scoped Classical
noncomputable section

variable {P N n m r e h t₀ : ℕ} {p t x y : ℤ} {g : Block}

theorem hit_congr (g : Block) (hxy : x ≡ y [ZMOD p^(e+1)]) (hr : r ≤ e+1) :
    Hit p r g x ↔ Hit p r g y := by
  have h := hxy.of_dvd (pow_dvd_pow p hr)
  exact and_congr (((Int.ModEq.refl g.a).mul h).add (.refl g.b)).dvd_iff
    (((Int.ModEq.refl g.c).mul h).add (.refl g.d)).dvd_iff

theorem stopping {e : ℕ} (hn : ¬Hit p (e+1) g x) :
    ∃ r ≤ e, Hit p r g x ∧ ¬Hit p (r+1) g x := by
  induction e with
  | zero => exact ⟨0,le_rfl,by simp [Hit],hn⟩
  | succ e ih =>
    by_cases h : Hit p (e+1) g x
    · exact ⟨e+1,le_rfl,h,hn⟩
    obtain ⟨r,hr,hh⟩ := ih h
    exact ⟨r,by omega,hh⟩

theorem ordinary_gain (hp : P.Prime) (hN : e < N) (ht : Exact P e t)
    (hg : Good P h g) (hm : h+e*(n+1) = 2*m)
    (hr : r ≤ e) (hx : Hit P r g x) (hn : ¬Hit P (r+1) g x) :
    gain P N t m n (g.push t x) =
      (P:ℝ)^r * W e (1-(P:ℝ)⁻¹) (P:ℝ)⁻¹ n (h+e-2*r) := by
  have hh := hx.height hg
  obtain ⟨w,hw,hw'⟩ := ordinary (Nat.prime_iff_prime_int.mp hp) ht hg hr hx hn
  rw [Nat.mul_succ] at hm
  rw [hw,gain_scale hp (by omega),corresponds hp hN ht n _ _ _ hw' (by omega)]

theorem primitive_period (hp : P.Prime) (hN : e < N) (ht : Exact P e t)
    (hg : Good P h g) (hm : h+e*(n+1) = 2*m)
    (hxy : x ≡ y [ZMOD (P:ℤ)^(e+1)]) :
    gain P N t m n (g.push t x) = gain P N t m n (g.push t y) := by
  by_cases hx : Hit P (e+1) g x
  · have hy := (hit_congr g hxy le_rfl).mp hx
    cases n with
    | zero =>
      rw [Nat.mul_one] at hm
      rw [gain_base hp hg ht hm hx,gain_base hp hg ht hm hy]
    | succ n =>
      have ih := corresponds hp hN ht n
      rw [free_next hp hg ht hm ih hx,free_next hp hg ht hm ih hy]
  obtain ⟨r,hr,hx,hn⟩ := stopping hx
  have hy := (hit_congr g hxy (by omega)).mp hx
  have hn' := mt (hit_congr g hxy (Nat.succ_le_succ hr)).mpr hn
  rw [ordinary_gain hp hN ht hg hm hr hx hn,ordinary_gain hp hN ht hg hm hr hy hn']

theorem second_only (hp : P.Prime) (ht : Exact P e t) (he : Exact P h g.det)
    (ha : (P:ℤ) ∣ g.a ∧ (P:ℤ) ∣ g.c) (hd : ¬Divides P g) (x : ℤ) :
    Good P (h+e) (g.push t x) := by
  refine ⟨?_,push_exact (Nat.prime_iff_prime_int.mp hp) ht he x⟩
  rintro ⟨h1,h2⟩
  exact hd ⟨ha.1,(dvd_add_right (dvd_mul_of_dvd_left ha.1 x)).mp h1,
    ha.2,(dvd_add_right (dvd_mul_of_dvd_left ha.2 x)).mp h2⟩

theorem unscale (hp : Prime p) (hd : Divides p g) (hh : Exact p h g.det) :
    ∃ w : Block, g = w.scale p ∧ 2 ≤ h ∧ Exact p (h-2) w.det := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := hd
  let w : Block := ⟨a,b,c,d⟩
  have hw : g = w.scale p := by
    cases g
    simp only [Block.scale,w,Block.mk.injEq]
    exact ⟨ha,hb,hc,hd⟩
  have he : g.det = p^2*w.det := by rw [hw,det_scale]
  have hh' : 2 ≤ h := by
    by_contra! hlt
    exact hh.2 ((pow_dvd_pow p (show h+1 ≤ 2 by omega)).trans ⟨_,he⟩)
  refine ⟨w,hw,hh',?_⟩
  have he' : Exact p (2+(h-2)) g.det := by rwa [Nat.add_sub_of_le hh']
  refine ⟨(divided hp.ne_zero 2 (h-2) he).mp he'.1,?_⟩
  rw [← divided hp.ne_zero 2 (h-2+1) he,← Nat.add_assoc]
  exact he'.2

theorem local_period (hp : P.Prime) (hN : e < N) (ht : Exact P e t)
    (hg : Exact P h g.det) (hm : h+e*(n+1) = 2*m)
    (hxy : x ≡ y [ZMOD (P:ℤ)^(e+1)]) :
    prob (P^N) (P^m) t n (g.push t x) = prob (P^N) (P^m) t n (g.push t y) := by
  induction m using Nat.strong_induction_on generalizing h g with
  | h m ih =>
    by_cases hd : Divides P g
    · obtain ⟨w,hw,hle,hh⟩ := unscale (Nat.prime_iff_prime_int.mp hp) hd hg
      have he : P^m = P*P^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      rw [hw,he,push_scale,push_scale,prob_scale _ _ _ hp.ne_zero,prob_scale _ _ _ hp.ne_zero]
      exact ih _ (by omega) hh (by omega)
    apply mul_left_cancel₀ (pow_ne_zero m (show (P:ℝ) ≠ 0 by exact_mod_cast hp.ne_zero))
    change gain P N t m n (g.push t x) = gain P N t m n (g.push t y)
    by_cases ha : (P:ℤ) ∣ g.a ∧ (P:ℤ) ∣ g.c
    · have hxy' : h+e+e*n = 2*m := by rw [Nat.mul_succ] at hm; omega
      have hc := corresponds hp hN ht n
      rw [hc _ _ _ (second_only hp ht hg ha hd x) hxy',
        hc _ _ _ (second_only hp ht hg ha hd y) hxy']
    exact primitive_period hp hN ht ⟨ha,hg⟩ hm hxy

end
end PaperII.Columns
