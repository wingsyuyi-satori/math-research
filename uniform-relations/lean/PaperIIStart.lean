module

public import PaperIIHeight
public import PaperIIFibres
public import PaperIICostLaw

@[expose] public section

namespace PaperII.Start
open LU Runs Cost Finset Quota RealBoxes

theorem log_start {u V r w : ℕ} (hV : 1 ≤ V) (hu : u ≤ V) (hr : r = 2^23*V^2)
    (hw : w = (r+2*u+11)/4) {b : ℕ} (h : 2^r ≤ w*2^(2*w+3)*b) :
    7*(r:ℝ)/16 ≤ L b := by
  have hv : V ≤ V^2 := by nlinarith
  have hp : 0 < r := by rw [hr]; positivity
  have hw' : 0 < w := by omega
  have hb : 0 < b := Nat.pos_of_mul_pos_left ((by positivity : 0 < 2^r).trans_le h)
  have he := log_nat (by positivity) h
  rw [log_pow',log_mul (by positivity) hb,log_mul hw' (by positivity),log_pow'] at he
  have hl : L w ≤ L r := log_nat hw' (by rw [hr] at *; omega)
  have hR : L r = 23 + 2*L V := by
    rw [hr,log_mul (by positivity) (by positivity),log_pow',Nat.cast_pow,L,Real.logb_pow]
    norm_num
  have hV' : L V ≤ V := (log_nat hV Nat.lt_two_pow_self.le).trans_eq (log_pow' V)
  have hbig : 8388608*(V:ℝ) ≤ r := by exact_mod_cast (show 8388608*V ≤ r by omega)
  have hw'' : 4*(w:ℝ) ≤ r+2*(V:ℝ)+11 := by exact_mod_cast (show 4*w ≤ r+2*V+11 by omega)
  push_cast at he
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  linarith only [hl,hR,hV',hbig,hw'',he,hV1]

theorem starting {s t M u V h r : ℕ} (hs : 0 < s) (ht : 0 < t) (hM : 0 < M)
    (hu : t ≤ 2^u) (hq : (s:ℝ)/t < 4) (hh : 80 ≤ h*Real.sqrt (4-(s:ℝ)/t))
    (hV : 1 ≤ V) (hu' : u ≤ V) (hr : r = 2^23*V^2) :
    ∃ D : Finset Word, 7*(r:ℝ)/16 ≤ L (#D) ∧ ∀ x ∈ D,
      Reduced x ∧ Bound 10 (eval ((s:ℝ)/t) x) ∧
      x.length ≤ 4*h*r ∧ σ x ≤ 4*h*r ∧ cost s t M x ≤ 4*h*r := by
  let w := (r+2*u+11)/4
  obtain ⟨D,hD,hd⟩ := raw (w:=w) hs ht hu hq hh r (by dsimp [w]; omega)
  obtain ⟨f,hf⟩ := boxes w (by dsimp [w]; omega)
  obtain ⟨a,ha,T,ht',hT⟩ := pigeon (fun x => f (eval ((s:ℝ)/t) x))
    (show D.Nonempty from card_pos.mp (by rw [hD]; positivity))
  refine ⟨T.image (fun x => diff x a),?_,?_⟩
  · have he : #(T.image (fun x => diff x a)) = #T :=
      card_image_iff.mpr (fun _ hx _ hy => diff_inj
        (hd _ (ht' _ hx).1).1 (hd _ (ht' _ hy).1).1 a)
    rw [he]
    rw [hD] at hT
    exact log_start hV hu' hr rfl hT
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨hrv,hlv,hbv⟩ := hd _ (ht' _ hv).1
  obtain ⟨hra,hla,hba⟩ := hd _ ha
  have hl : (diff v a).length ≤ 4*h*r := by
    linarith only [diff_length v a,hlv,hla]
  refine ⟨diff_reduced hrv hra,?_,hl,(σ_length _).trans hl,
    (length_bound _ _ hM _).trans hl⟩
  rw [diff_eval]
  exact hf _ _ (det_eval _ _) (det_eval _ _) hbv hba (ht' _ hv).2

end PaperII.Start
