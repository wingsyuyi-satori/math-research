import Seven.Fold

namespace Seven

/-- Each row contains the numerator, two end digits, and all interior digits. -/
def cert (K n p a d : ℕ) (w : List ℕ) : Bool :=
  decide (2 ≤ a) && decide (a < K) && decide (2 ≤ d) && decide (d < K) &&
  w.all (fun z => decide (1 ≤ z ∧ z ≤ K)) &&
  (mat ((a::w)++[d])).a == 7^n && (mat ((a::w)++[d])).c == p

theorem cert_sound {K n p a d : ℕ} {w : List ℕ} (h : cert K n p a d w = true) :
    Strong K (7^n) ∧ 0 < p ∧ p < 7^n ∧ p.Coprime (7^n) ∧ Steps K (7^n) p := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hak⟩,hd⟩,hdk⟩,hw⟩,hq⟩,hp⟩ := h
  refine ⟨⟨a,d,w,ha,hak,hd,hdk,hw,hq⟩,?_⟩
  have hv : Valid K (a::w) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    · exact hw _ hz
  have he := euclid hv hd hdk.le
  dsimp only at he
  rwa [hq,hp] at he

def Tower (K c : ℕ) : Prop := ∀ j, HasNumerator K (7^(c*2^j))

theorem Tower.raise {K J c : ℕ} (h : Tower K c) (hle : K ≤ J) : Tower J c := by
  intro j
  obtain ⟨p,hp,hq,hco,hs⟩ := h j
  refine ⟨p,hp,hq,hco,?_⟩
  clear hp hq hco
  generalize 7^(c*2^j) = q at hs ⊢
  induction hs with
  | stop n => exact Steps.stop n
  | step hp h1 h2 _ ih => exact Steps.step hp h1 (h2.trans hle) ih

theorem one_tower (h2 : Strong 3 (7^2)) : Tower 3 1 := by
  intro j
  cases j with
  | zero =>
    change HasNumerator 3 7
    have he := euclid (w := [3]) (d := 2) (K := 3) (by simp [Valid]) (by decide) (by decide)
    exact ⟨2,he⟩
  | succ j =>
    rw [pow_succ,mul_comm (2^j),one_mul]
    exact h2.tower j

end Seven
