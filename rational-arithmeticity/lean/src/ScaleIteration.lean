module

public import CoreGeometry
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Find

@[expose] public section

-- Source module RealSupport
section

/-!
# The real midpoint contribution to the cubic inequality

For an integral quotient in a shell m use the location bound
on its possible inverse first factors. No angular measure is used.
-/

noncomputable section
namespace Route.Arch

open Finset Collision Scale

variable {n j : ℕ}

def fiber (S : Finset Mat) (n : ℕ) (b : Mat → ℕ) (Y : Mat) :=
  (S.image (location n)).filter fun i => Y ∈ quotients S (location n) b i

theorem fiber_card (S : Finset Mat) (b : Mat → ℕ) (hs : ∀ x ∈ S, Wide n x)
    (Y : Mat) (hj : (2:ℚ)^j ≤ height Y) :
    (fiber S n b Y).card ≤ 2^29*2^(2*n-j) := by
  let T := S.filter fun x => x*Y⁻¹ ∈ S
  have ht : ∀ x ∈ T, Wide n x ∧ Wide n (x*Y⁻¹) :=
    fun x hx => ⟨hs x (mem_filter.mp hx).1, hs _ (mem_filter.mp hx).2⟩
  refine (card_le_card ?_).trans (midpoint T Y ht hj)
  intro i hi
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp (mem_filter.mp hi).2
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa using (mem_filter.mp hv).1⟩,he⟩

theorem support_shells (S : Finset Mat) (b : Mat → ℕ) (hs : ∀ x ∈ S, Wide n x)
    (T : ℕ → Finset Mat) (ht : ∀ j, ∀ Y ∈ T j, (2:ℚ)^j ≤ height Y)
    (hq : ∀ x ∈ S, ∀ v ∈ S, b x = b v → ∃ j ≤ 2*n+9, v⁻¹*x ∈ T j) :
    support S (location n) b ≤
      ∑ j ∈ range (2*n+9+1), (T j).card * ((2:ℝ)^29*2^(2*n-j)) := by
  let I := S.image (location n)
  let J := range (2*n+9+1)
  let Q := quotients S (location n) b
  have hi (i : ℕ) : Q i ⊆ J.biUnion (fun j => (T j).filter fun Y => Y ∈ Q i) := by
    intro Y hy
    have hy' := hy
    obtain ⟨x,hx,hY⟩ := mem_biUnion.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hY
    obtain ⟨j,hj,hm⟩ := hq x (mem_filter.mp hx).1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.symm
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),mem_filter.mpr ⟨hm,hy'⟩⟩
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, ∑ Y ∈ T j, if Y ∈ Q i then (1:ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      have h := (card_le_card (hi i)).trans card_biUnion_le
      simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast h
    _ = ∑ j ∈ J, ∑ Y ∈ T j, ((fiber S n b Y).card:ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun Y _ => ?_
      rw [← sum_filter]
      simp [fiber,Q,I]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun Y hY => by exact_mod_cast fiber_card S b hs Y (ht _ _ hY)

def density (T : ℕ → Finset Mat) (j : ℕ) : ℝ :=
  ((T j).card:ℝ)/(2:ℝ)^(2*j)

theorem weight_le (hj : j ≤ 2*n+9) (a : ℕ) :
    (a:ℝ) * (2^29*2^(2*n-j)) ≤
      2^38*((2:ℝ)^(2*n))^2 * ((2:ℝ)^j * ((a:ℝ)/2^(2*j)) / 2^(2*n)) := by
  have h : (2:ℝ)^(29+(2*n-j)+j) ≤ 2^(38+2*n) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add,pow_add,pow_add] at h
  rw [show 2*j=j+j by omega,pow_add (2:ℝ) j j]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) a)]

theorem support_mass (S : Finset Mat) (b : Mat → ℕ) (hs : ∀ x ∈ S, Wide n x)
    (T : ℕ → Finset Mat) (ht : ∀ j, ∀ Y ∈ T j, (2:ℚ)^j ≤ height Y)
    (hq : ∀ x ∈ S, ∀ v ∈ S, b x = b v → ∃ j ≤ 2*n+9, v⁻¹*x ∈ T j)
    {K : ℕ} (hk : 9 ≤ K) :
    support S (location n) b ≤ 2^38*((2:ℝ)^(2*n))^2 *
      (mass (density T) (2*n+K) / 2^(2*n)) := by
  refine (support_shells S b hs T ht hq).trans ?_
  unfold mass density
  rw [Finset.sum_div,mul_sum]
  refine le_trans (b := ∑ j ∈ range (2*n+9+1), 2^38*((2:ℝ)^(2*n))^2 *
    ((2:ℝ)^j * (((T j).card:ℝ)/2^(2*j)) / 2^(2*n))) ?_ ?_
  · exact sum_le_sum fun j hj => weight_le (Nat.le_of_lt_succ (mem_range.mp hj)) _
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)

end Route.Arch
end
end

-- Source module ScaleCrossing
section

/-!
# Scale selection with integer losses

F n a means that the density at scale n is at least 2^(-a).
We never take logarithms of empty shells. The scale and the allowed
loss are both positive integers. Exponent 100 is an absolute choice.
-/

namespace Route.Scale

abbrev Family := ℕ → ℕ → Prop

/-- Initial scales can have arbitrarily small relative loss.
The lower bound L on the allowed loss is harmless by monotonicity. -/
def Seeds (F : Family) : Prop :=
  ∀ B L : ℕ, ∃ n a, F n a ∧ L ≤ a ∧ B*a ≤ n

/-- The target scale v can always be crossed with small loss. -/
def Cross (F : Family) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ v : ℕ, 0 < v →
    ∃ n a, F n a ∧ v ≤ n ∧ 0 < a ∧ a^100 ≤ C*v

/-- Both bounds on the new scale are uniform. -/
structure Hop (F : Family) (n a m b : ℕ) : Prop where
  mem : F m b
  grow : 3*n ≤ 2*m
  upper : m ≤ 3*n
  old : a ≤ b
  slow : 1000*b ≤ 1001*a

def Slow (F : Family) : Prop :=
  ∃ B L : ℕ, 0 < B ∧ 0 < L ∧
    ∀ n a, F n a → L ≤ a → B*a ≤ n → ∃ m b, Hop F n a m b

def Curved (F : Family) : Prop :=
  ∃ B L M : ℕ, 0 < B ∧ 0 < L ∧ 0 < M ∧
    ∀ n a, F n a → L ≤ a → B*a ≤ n →
      ∃ m b, Hop F n a m b ∧ (b-a)^100 ≤ M*a

variable {F : Family} {n a m b B L C : ℕ}

theorem Curved.slow (h : Curved F) : Slow F := by
  obtain ⟨B,L,M,hB,hL,_,hs⟩ := h
  refine ⟨B,L,hB,hL,?_⟩
  intro n a hf hl hb
  obtain ⟨m,b,h',_⟩ := hs n a hf hl hb
  exact ⟨m,b,h'⟩

theorem Hop.propagate (h : Hop F n a m b) (hc : B*a ≤ n) : B*b ≤ m := by
  have h₁ : 1000*(B*b) ≤ 1001*(B*a) := by
    rw [mul_left_comm,mul_left_comm 1001]
    exact Nat.mul_le_mul_left _ h.slow
  have h₂ := h.grow
  omega

theorem Hop.power (h : Hop F n a m b) (hc : a^100 ≤ C*n) : b^100 ≤ C*m := by
  have h₁ : 2*b^100 ≤ 3*a^100 := by
    apply le_of_mul_le_mul_left _ (by decide : 0 < (1000:ℕ)^100)
    calc
      _ = 2*(1000*b)^100 := by rw [mul_pow];ring
      _ ≤ 2*(1001*a)^100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.slow _)
      _ = (2*1001^100)*a^100 := by rw [mul_pow,mul_assoc]
      _ ≤ (3*1000^100)*a^100 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have h₂ : 3*(C*n) ≤ 2*(C*m) := by
    rw [mul_left_comm,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ h.grow
  omega

theorem reach (hL : 0 < L) (hB : 0 < B)
    (hs : ∀ n a, F n a → L ≤ a → B*a ≤ n → ∃ m b, Hop F n a m b)
    (v A : ℕ) (hA : 3 ≤ A) (k : ℕ)
    (hf : F n a) (hl : L ≤ a) (hb : B*a ≤ n)
    (hc : a^100 ≤ C*n) (hu : n ≤ A*v) (hk : v ≤ n+k) :
    ∃ r d, F r d ∧ v ≤ r ∧ 0 < d ∧ d^100 ≤ (C*A)*v := by
  induction k generalizing n a with
  | zero =>
    rw [Nat.add_zero] at hk
    exact ⟨n,a,hf,hk,hL.trans_le hl,hc.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hu)⟩
  | succ k ih =>
    by_cases hr : v ≤ n
    · exact ⟨n,a,hf,hr,hL.trans_le hl,hc.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hu)⟩
    obtain ⟨m,b,h⟩ := hs n a hf hl hb
    have hm : m ≤ A*v := h.upper.trans (Nat.mul_le_mul hA (by omega))
    have hn : 0 < n := (Nat.mul_pos hB (hL.trans_le hl)).trans_le hb
    have hg := h.grow
    exact ih h.mem (hl.trans h.old) (h.propagate hb) (h.power hc) hm (by omega)

theorem cross (hseed : Seeds F) (h : Slow F) : Cross F := by
  obtain ⟨B,L,hB,hL,hs⟩ := h
  obtain ⟨n,a,hf,hl,hb⟩ := hseed B L
  have ha : 0 < a := hL.trans_le hl
  have hn := (Nat.mul_pos hB ha).trans_le hb
  refine ⟨a^100*(3+n),by positivity,?_⟩
  intro v hv
  exact reach hL hB hs v (3+n) (by omega) v hf hl hb
    (Nat.le_mul_of_pos_right _ hn)
    ((show n ≤ 3+n by omega).trans (Nat.le_mul_of_pos_right _ hv)) (by omega)

end Route.Scale
end

-- Source module ScaleBootstrap
section

/-!
# Transfer between archimedean and finite-place scales

A Step is what one gets after cutting off the geometric tails of a
midpoint estimate. The same numerical argument applies in both
directions. A single good real shell with free products is enough for
the first pass. All later passes use the two midpoint steps alone.
-/

namespace Route.Scale

variable {F E D : Family} {K n a d m : ℕ}

def Step (F E : Family) (K : ℕ) : Prop :=
  ∀ n a, F n a → K ≤ n → 0 < a → ∀ t d, E t d → K*a ≤ t → 0 < d →
    ∃ m, 2*n ≤ m+K*(a+d) ∧ m ≤ 2*n+K ∧ F m (a+K*d)

def Small (E : Family) (K : ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ a, L ≤ a →
    ∃ t d, E t d ∧ K*a ≤ t ∧ 0 < d ∧ 1000*K*d ≤ a

def Products (E : Family) : Prop :=
  ∀ R : ℕ, ∃ w c : ℕ, 0 < w ∧ 0 < c ∧ R*c ≤ w ∧
    ∀ j : ℕ, 0 < j → ∃ t ≥ j*w, E t (j*c)

theorem products_seeds (h : Products E) : Seeds E := by
  intro B L
  obtain ⟨w,c,_,hc,hl,hp⟩ := h B
  obtain ⟨t,ht,he⟩ := hp (L+1) (Nat.succ_pos _)
  refine ⟨t,(L+1)*c,he,le_trans (by omega : L ≤ L+1) (Nat.le_mul_of_pos_right _ hc),?_⟩
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left (L+1) hl).trans ht

theorem products_small (hK : 0 < K) (h : Products E) : Small E K := by
  obtain ⟨w,c,hw,hc,hl,hp⟩ := h (2000*K*K)
  refine ⟨w,hw,?_⟩
  intro a ha
  let j := K*a/w+1
  have hj : 0 < j := Nat.succ_pos _
  have h₁ : K*a ≤ j*w := by
    have hdiv := Nat.mod_add_div (K*a) w
    have hmod := Nat.mod_lt (K*a) hw
    rw [show j*w = w*(K*a/w) + w by unfold j;ring]
    omega
  have h₂ : j*w ≤ 2*K*a := by
    have hdiv := Nat.div_mul_le_self (K*a) w
    have ht := Nat.le_mul_of_pos_left a hK
    rw [show j*w = (K*a/w)*w + w by unfold j;ring,mul_assoc 2 K]
    omega
  obtain ⟨t,ht,he⟩ := hp _ hj
  refine ⟨t,j*c,he,h₁.trans ht,Nat.mul_pos hj hc,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*K)
  calc
    _ = j*(2000*K*K*c) := by ring
    _ ≤ j*w := Nat.mul_le_mul_left _ hl
    _ ≤ _ := h₂

theorem step_hop (hK : 0 < K) (ha : 0 < a) (hn : 4*K*a ≤ n)
    (hc : 1000*K*d ≤ a) (h₁ : 2*n ≤ m+K*(a+d)) (h₂ : m ≤ 2*n+K)
    (hf : F m (a+K*d)) : Hop F n a m (a+K*d) := by
  have h₃ : K ≤ n := (Nat.le_mul_of_pos_right K ha).trans
    (le_trans (by rw [mul_assoc];omega : K*a ≤ 4*K*a) hn)
  rw [mul_assoc] at hc hn
  rw [mul_add] at h₁
  have h₄ := Nat.le_mul_of_pos_left a hK
  exact ⟨hf,by omega,by omega,by omega,by omega⟩

theorem slow_of_small (hK : 0 < K) (hstep : Step F E K) (h : Small E K) :
    Slow F := by
  obtain ⟨L,hL,hl⟩ := h
  refine ⟨4*K,L,by positivity,hL,?_⟩
  intro n a hf ha hn
  obtain ⟨t,d,he,ht,hd,hc⟩ := hl a ha
  have hp := hL.trans_le ha
  have hk : K ≤ n := (Nat.le_mul_of_pos_right K hp).trans
    (le_trans (by rw [mul_assoc];omega : K*a ≤ 4*K*a) hn)
  obtain ⟨m,h₁,h₂,hm⟩ := hstep n a hf hk hp t d he ht hd
  exact ⟨m,a+K*d,step_hop hK hp hn hc h₁ h₂ hm⟩

theorem scaled_loss {C : ℕ} (ha : 0 < a) (hL : (1000*K)^100*C*K ≤ a)
    (hd : d^100 ≤ C*(K*a)) : 1000*K*d ≤ a := by
  have h : (1000*K*d)^100 ≤ a^100 := by
    calc
      _ = (1000*K)^100*d^100 := mul_pow _ _ _
      _ ≤ (1000*K)^100*(C*(K*a)) := Nat.mul_le_mul_left _ hd
      _ = (1000*K)^100*C*K*a := by ring
      _ ≤ a*a := Nat.mul_le_mul_right _ hL
      _ = a^2 := (sq _).symm
      _ ≤ _ := Nat.pow_le_pow_right ha (by decide)
  by_contra! hn
  exact (Nat.pow_lt_pow_left hn (by decide : (100:ℕ) ≠ 0)).not_ge h

theorem curved_of_cross (hK : 0 < K) (hstep : Step F E K) (h : Cross E) :
    Curved F := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨4*K,(1000*K)^100*C*K,K^100*C*K,by positivity,by positivity,by positivity,?_⟩
  intro n a hf ha hn
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨t,d,he,ht,hd,hcost⟩ := hc (K*a) (by positivity)
  have hk : K ≤ n := (Nat.le_mul_of_pos_right K hp).trans
    (le_trans (by rw [mul_assoc];omega : K*a ≤ 4*K*a) hn)
  obtain ⟨m,h₁,h₂,hm⟩ := hstep n a hf hk hp t d he ht hd
  refine ⟨m,a+K*d,step_hop hK hp hn (scaled_loss hp ha hcost) h₁ h₂ hm,?_⟩
  rw [Nat.add_sub_cancel_left,mul_pow]
  exact (Nat.mul_le_mul_left (K^100) hcost).trans_eq (by ring)

theorem bootstrap (hK : 0 < K) (ha : Seeds F) (hd : Seeds D)
    (h₀ : Products E) (ht : Step F E K) (hr : Step D F K)
    (hh : Step F D K) : Curved F := by
  have hfirst := cross ha (slow_of_small hK ht (products_small hK h₀))
  have hreal := cross hd (curved_of_cross hK hr hfirst).slow
  exact curved_of_cross hK hh hreal

end Route.Scale
end

-- Source module ScaleIteration
section

/-!
# Quantitative scale iteration with a running maximum

Along a sequence of k hops, let u be the largest of the initial
loss and all the successive increases. Then a ≤ (k+1)u and
u^100 ≤ C a at the last scale. This avoids real fractional powers
and gives a^99 ≤ C(k+1)^100. Every two hops at least double n.
-/

namespace Route.Scale

variable {F : Family} {B L M C : ℕ}

def State (F : Family) (B L C i n a u : ℕ) : Prop :=
  F n a ∧ L ≤ a ∧ B*a ≤ n ∧ a ≤ (i+1)*u ∧ u^100 ≤ C*a

theorem next_state {i n a u : ℕ}
    (hc : M ≤ C)
    (hs : ∀ n a, F n a → L ≤ a → B*a ≤ n →
      ∃ m b, Hop F n a m b ∧ (b-a)^100 ≤ M*a)
    (st : State F B L C i n a u) :
    ∃ m b w, State F B L C (i+1) m b w ∧ 3*n ≤ 2*m := by
  obtain ⟨hf,hl,hb,ha,hu⟩ := st
  obtain ⟨m,b,h,hcost⟩ := hs n a hf hl hb
  let w := max u (b-a)
  refine ⟨m,b,w,⟨h.mem,hl.trans h.old,h.propagate hb,?_,?_⟩,h.grow⟩
  · have hw := ha.trans (Nat.mul_le_mul_left _ (show u ≤ w from le_max_left _ _))
    have hx : b-a ≤ w := le_max_right _ _
    rw [Nat.add_mul (i+1) 1 w,one_mul]
    omega
  · rcases le_total u (b-a) with h₁ | h₁
    · rw [show w = b-a from max_eq_right h₁]
      exact hcost.trans (Nat.mul_le_mul hc h.old)
    · rw [show w = u from max_eq_left h₁]
      exact hu.trans (Nat.mul_le_mul_left _ h.old)

theorem double_walk (hc : M ≤ C)
    (hs : ∀ n a, F n a → L ≤ a → B*a ≤ n →
      ∃ m b, Hop F n a m b ∧ (b-a)^100 ≤ M*a)
    (st : ∃ n a u, State F B L C 0 n a u ∧ 1 ≤ n) (k : ℕ) :
    ∃ n a u, State F B L C (2*k) n a u ∧ 2^k ≤ n := by
  induction k with
  | zero => simpa using st
  | succ k ih =>
    obtain ⟨n,a,u,h,hn⟩ := ih
    obtain ⟨m,b,w,h₁,hm⟩ := next_state hc hs h
    obtain ⟨r,d,z,h₂,hr⟩ := next_state hc hs h₁
    rw [show 2*(k+1) = 2*k+1+1 by omega,pow_succ]
    exact ⟨r,d,z,h₂,by omega⟩

theorem eliminate {i a u : ℕ} (ha : 0 < a) (hl : a ≤ (i+1)*u)
    (hu : u^100 ≤ C*a) : a^99 ≤ C*(i+1)^100 := by
  apply le_of_mul_le_mul_right _ ha
  calc
    _ = a^100 := (pow_succ _ 99).symm
    _ ≤ ((i+1)*u)^100 := Nat.pow_le_pow_left hl _
    _ = (i+1)^100*u^100 := mul_pow _ _ _
    _ ≤ (i+1)^100*(C*a) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

theorem iterate (hseed : Seeds F) (h : Curved F) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, ∃ n a, F n a ∧ 2^k ≤ n ∧ 0 < a ∧
      a^99 ≤ C*(2*k+1)^100 := by
  obtain ⟨B,L,M,hB,hL,hM,hs⟩ := h
  obtain ⟨n₀,a₀,hf,hl,hb⟩ := hseed B L
  let C := M+a₀^100
  have ha := hL.trans_le hl
  have hn := (Nat.mul_pos hB ha).trans_le hb
  have hc : M ≤ C := Nat.le_add_right _ _
  have h₀ : State F B L C 0 n₀ a₀ a₀ :=
    ⟨hf,hl,hb,by simp,(Nat.le_add_left _ M).trans (Nat.le_mul_of_pos_right _ ha)⟩
  refine ⟨C,hM.trans_le hc,?_⟩
  intro k
  obtain ⟨n,a,u,⟨hf',hl',_,ha',hu'⟩,hn'⟩ := double_walk hc hs ⟨n₀,a₀,a₀,h₀,hn⟩ k
  exact ⟨n,a,hf',hn',hL.trans_le hl',eliminate (hL.trans_le hl') ha' hu'⟩

set_option exponentiation.threshold 11000 in
theorem simplify_power {t a : ℕ} (ht : 0 < t) (hc : C*3^100 ≤ t)
    (h : a^99 ≤ C*(2*t^100+1)^100) : a ≤ t^102 := by
  have hs : 2*t^100+1 ≤ 3*t^100 := by
    have := pow_pos ht 100
    omega
  have h₁ : a^99 ≤ (t^102)^99 := by
    calc
      a^99 ≤ C*(3*t^100)^100 := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
      _ = C*3^100*(t^100)^100 := by rw [mul_pow,←mul_assoc]
      _ ≤ t*(t^100)^100 := Nat.mul_le_mul_right _ hc
      _ ≤ _ := by
        rw [←pow_mul,←pow_succ',←pow_mul]
        exact Nat.pow_le_pow_right ht (by decide)
  by_contra! ha
  exact (Nat.pow_lt_pow_left ha (by decide : (99:ℕ) ≠ 0)).not_ge h₁

theorem iterate_at_scale (hseed : Seeds F) (h : Curved F) :
    ∃ T : ℕ, ∀ t ≥ T, ∃ n a, F n a ∧ 2^(t^100) ≤ n ∧ 0 < a ∧ a ≤ t^102 := by
  obtain ⟨C,_,hh⟩ := iterate hseed h
  refine ⟨C*3^100+1,?_⟩
  intro t ht
  obtain ⟨n,a,hf,hn,ha,hb⟩ := hh (t^100)
  exact ⟨n,a,hf,hn,ha,simplify_power (C:=C) (t:=t) ((Nat.succ_pos _).trans_le ht)
    (Nat.le_of_succ_le ht) hb⟩

end Route.Scale
end

-- Source module ScaleMatching
section

/-!
# Growth in products of real shells

This supplies the powers required by the scale iteration.
-/

namespace Route.Scale

open Finset

/-- Real products of length j at scale 2^(jw). The mass function
is the sum of the shell densities with weights 2^m, m ≤ jw. -/
def Blocks (g : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∃ w c : ℕ, 0 < w ∧ 0 < c ∧ R*c ≤ w ∧
    ∀ j : ℕ, 0 < j → (2:ℝ)^(j*w) ≤ 2^(j*c)*mass g (j*w)

variable {f g : ℕ → ℝ} {K : ℕ}

theorem mass_mono (hg : Bounded g K) {m n : ℕ} (h : m ≤ n) : mass g m ≤ mass g n := by
  unfold mass
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun i _ _ => mul_nonneg (by positivity) (hg i).1)

theorem blocks_products (hg : Bounded g K) (h : Blocks g) : Products (loss g) := by
  intro R
  obtain ⟨w,c,_,hc,hr,hs⟩ := h ((R+2)*(K+4))
  let b := c+K+3
  have hb : 0 < b := by unfold b;omega
  have h₁ : b ≤ (K+4)*c := by
    have hpos := Nat.le_mul_of_pos_right (K+3) hc
    rw [show (K+4)*c=(K+3)*c+c by ring]
    unfold b
    omega
  have h₂ : R*b+b ≤ w := by
    rw [←Nat.succ_mul]
    exact (Nat.mul_le_mul (by omega : R+1 ≤ R+2) h₁).trans (by rwa [mul_assoc] at hr)
  have hw : 0 < w-b := by
    have hx : (R+2)*b ≤ w :=
      (Nat.mul_le_mul_left _ h₁).trans (by rwa [mul_assoc] at hr)
    rw [Nat.succ_mul] at hx
    have h₃ : 0 < (R+1)*b := Nat.mul_pos (Nat.succ_pos R) hb
    omega
  refine ⟨w-b,b,hw,hb,by omega,?_⟩
  intro j hj
  have hm := (hs j hj).trans (mul_le_mul_of_nonneg_left
    (mass_mono hg (Nat.le_add_right (j*w) K)) (by positivity))
  obtain ⟨t,ht,_,ht'⟩ := nearby hg hm
  have hjb : j*c+K+3 ≤ j*b := by
    have hpos := Nat.le_mul_of_pos_left (K+3) hj
    rw [show j*b=j*c+j*(K+3) by unfold b;ring]
    omega
  exact ⟨t,by rw [Nat.mul_sub];omega,ht'.mono hjb⟩

end Route.Scale
end
