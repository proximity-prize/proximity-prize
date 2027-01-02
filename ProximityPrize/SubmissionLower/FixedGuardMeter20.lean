import ProximityPrize.SubmissionLower.ClaimIndex37p0x19
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXp gXe gUy gwU aaq.gT8 gUu
namespace pra

private theorem band {D d r : ℕ} (hd : d ≤ D) :
    d^2*((16*D+27*r)*(r+D)) ≤ D^2*((16*d+27*r)*(r+d)) := by
  have h₁ : d*(16*D+27*r) ≤ D*(16*d+27*r) := by
    nlinarith only [Nat.mul_le_mul_right (27*r) hd]
  have h₂ : d*(r+D) ≤ D*(r+d) := by
    nlinarith only [Nat.mul_le_mul_right r hd]
  simpa only [sq, mul_mul_mul_comm d d, mul_mul_mul_comm D D] using Nat.mul_le_mul h₁ h₂

private theorem bound {D d d₀ y k k' K r t T f l u : ℕ} (hy : 0 < y)
    (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hD : d ≤ D) (ht : t ≤ T) (hk : k ≤ K) (hk' : K ≤ k')
    (ha : T / (y * (r+d₀)) + 2 + k'*l ≤ u)
    (hs : 4*(T+y*(r+D))*D^2 ≤ l*k^2*f*(16*D+27*r)*(r+D)*y) :
    let n := t / (y*(r+d))
    n+2+K*l ≤ u ∧ 4*(n+1)*d^2 ≤ l*K^2*f*(16*d+27*r) := by
  let n := t / (y*(r+d))
  have hn : n ≤ T / (y*(r+d₀)) := le_trans
    (Nat.div_le_div_right ht) (Nat.div_le_div_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hd r))
      (Nat.mul_pos hy (by omega)))
  have hh : (n+1)*(y*(r+d)) ≤ T+y*(r+D) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add ((Nat.div_mul_le_self _ _).trans ht)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left hD r))
  refine ⟨(Nat.add_le_add (Nat.add_le_add_right hn 2) (Nat.mul_le_mul_right l hk')).trans ha,?_⟩
  have hp : 0 < (y*(r+d))*((16*D+27*r)*(r+D)) := by
    have : 0 < D := by omega
    have : 0 < d := by omega
    positivity
  change 4*(n+1)*d^2 ≤ _
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = 4*((n+1)*(y*(r+d)))*(d^2*((16*D+27*r)*(r+D))) := by ring
    _ ≤ 4*(T+y*(r+D))*(D^2*((16*d+27*r)*(r+d))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) (band hD)
    _ = 4*(T+y*(r+D))*D^2*((16*d+27*r)*(r+d)) := by ring
    _ ≤ l*k^2*f*(16*D+27*r)*(r+D)*y*((16*d+27*r)*(r+d)) := Nat.mul_le_mul_right _ hs
    _ = l*k^2*f*(16*d+27*r)*((y*(r+d))*((16*D+27*r)*(r+D))) := by ring
    _ ≤ _ := by gcongr

private theorem aS6 {z z₁ k K c f N : ℕ} (hk : 0 < k) (hK : k ≤ K) (hz : z ≤ z₁) :
    p4 z (K+c) N * f ≤ p4 z₁ (k+c) N * f := by
  have hi : 0 < K+c := by omega
  have hj : 0 < k+c := by omega
  rw [g73 hi,g73 hj,aR4 hi (.inr rfl),aR4 hj (.inr rfl)]
  apply Nat.mul_le_mul_right
  apply Finset.sum_le_sum
  intro i _
  exact Nat.pow_le_pow_left (tsub_le_tsub hz (Nat.mul_le_mul_left i (Nat.add_le_add_right hK c))) _

variable {G : gUy} {E V : giA} {p : gUx} {R : gwX}
    {l j g B U C W : ℕ}
private theorem afn (h₁ : R.x ≤ 0) (h₂ : R.y ≤ 0) (hB : B ≤ C) (hU : U ≤ W) :
    count R j g C W ≤ count R j g B U := by
  rw [count.eq,count.eq]
  have a := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hB) h₁
  have b := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hU) h₂
  omega

def ncG (G : gUy) (R : gwX) (j g B U : ℕ) :=
 giF * count G.fee j g B U - G.tax * (count R j g B U * giF + 1)

private theorem funds_mono (h₁ : G.fee.x ≤ (G.tax:ℤ)*R.x) (h₂ : G.fee.y ≤ (G.tax:ℤ)*R.y)
    (hB : B ≤ C) (hU : U ≤ W) (hR : 0 < count R j g C W) (hQ : 0 < count R j g B U)
    : ncG G R j g C W ≤ ncG G R j g B U := by
  have hx := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hB) (sub_nonpos.mpr h₁)
  have hy := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hU) (sub_nonpos.mpr h₂)
  have h : G.fee.eval j g C W - G.tax*(R.eval j g C W+1) ≤
      G.fee.eval j g B U - G.tax*(R.eval j g B U+1) := by
    unfold gwX.eval
    linear_combination (giF:ℤ)*hx + (giF:ℤ)*hy
  have aux {x y : ℕ} (hr : 0 < count R j g x y) :
      ncG G R j g x y = (G.fee.eval j g x y-G.tax*(R.eval j g x y+1)).toNat := by
    rw [ncG,← count.eval, (gUu.aDU (count.eval R j g x y) hr).2.2.2.2]
    rw [←Nat.cast_succ,←Nat.cast_mul,Nat.succ_eq_add_one]
    omega
  rw [aux hR,aux hQ]
  exact Int.toNat_le_toNat h
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def boxed (G : gUy) (V : giA) (p : gUx) (l : ℕ) (R : gwX)
    (j g : ℕ) : Bool :=
 let a := count R j g V.b0 V.u0
 let b := count R j g V.b1 V.u1
 let m0 := giF *ₙ count G.fee j g V.b1 V.u1 -ₙ G.tax *ₙ (b *ₙ giF +ₙ 1)
 let k := m p.v j g p.s V.b0 V.u0
 let k' := m p.v j g p.s V.b1 V.u1
 let z := m p.v j g p.s 144503 63003 +ₙ (p.base +ₙ p.aIb *ₙ a)
 let h := h p.v j g p.s
 let c := m p.v j g p.s G.r G.w
 let d := 720000000000000 *ₙ b
 let N := 144500 /ₙ (G.r +ₙ V.b0) +ₙ 1
 let D := 720000000000000 *ₙ a
 let t := p4 z (k +ₙ c) N *ₙ p.f
 let y := 17280 *ₙ h ^ₙ 2
 let r := c *ₙ p.f
 let s := t /ₙ (y *ₙ (r +ₙ d))
 (1 ≤ₙ b) && (1 ≤ₙ h) && (1 ≤ₙ k) && (1 ≤ₙ c) && (1 ≤ₙ p.f) &&
 (s +ₙ 2 +ₙ k' *ₙ l ≤ₙ m0) && (4 *ₙ (t +ₙ y *ₙ (r +ₙ D)) *ₙ D ^ₙ 2 ≤ₙ l *ₙ k ^ₙ 2 *ₙ p.f *ₙ (16 *ₙ D +ₙ 27 *ₙ r) *ₙ (r +ₙ D) *ₙ y)
def policy (G : gUy) (R : gwX) : Bool :=
 decide (R.x≤0 ∧ R.y≤0 ∧ G.fee.x ≤ G.tax*R.x ∧ G.fee.y ≤ G.tax*R.y)
def boxFace (G : gUy) (E V : giA) (p : gUx) (l : ℕ) (R : gwX) :=
 fuK E fun j g => (((V.b0 ≤ₙ V.b1) && (V.u0 ≤ₙ V.u1) && policy G R) && boxed G V p l R j g) || fuK V (gUu.aav G V p l R j g)
def boxLoop (B : gUy) (E V : giA) (p : gUx) (L M : gwX) : Bool :=
  bmB E V p && (p.last ≤ₙ p.slope) &&
  boxFace B E V p p.slope L && boxFace B E V p p.last M

theorem boxed.sound (hs : 33*p.v ≤ p.s) (hb : V.b0 ≤ B) (hw : V.u0 ≤ U)
    (hb' : B ≤ V.b1) (hw' : U ≤ V.u1) (hq : policy G R = true)
    (hz : boxed G V p l R j g = true) : G.g6O V p l R j g B U := by
  simp only [policy,decide_eq_true_eq] at hq
  obtain ⟨hx,hy,hx',hy'⟩ := hq
  simp only [boxed,Bool.and_eq_true,Nat.ble_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨hn,hh⟩,hk⟩,hc⟩,hf⟩,ha⟩,hl⟩ := hz
  have ha₀ := afn (j:=j) (g:=g) hx hy hb hw
  have hb₀ := afn (j:=j) (g:=g) hx hy hb' hw'
  have hn₀ : 0 < count R j g B U := hn.trans hb₀
  have hq := funds_mono hx' hy' hb' hw' hn hn₀
  have hm : m p.v j g p.s V.b0 V.u0 ≤ m p.v j g p.s B U :=
    gjO.asC hs le_rfl le_rfl hb hw
  have hm' : m p.v j g p.s B U ≤ m p.v j g p.s V.b1 V.u1 :=
    gjO.asC hs le_rfl le_rfl hb' hw'
  have hv := aS6 (f:=p.f) (c:=m p.v j g p.s G.r G.w)
    (N:=144500/(G.r+V.b0)+1) hk hm
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left p.aIb ha₀) p.base)
       (m p.v j g p.s 144503 63003))
  have hd : 0 < 720000000000000 * count R j g V.b1 V.u1 := Nat.mul_pos (by decide) hn
  have hr := bound (Nat.mul_pos (by decide : 0 < 17280) (Nat.pow_pos (n:=2) hh))
    hd (Nat.mul_le_mul_left _ hb₀) (Nat.mul_le_mul_left _ ha₀) hv hm hm' ha hl
  apply gUu.aav.sound
  simp only [gUu.aav,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
  refine ⟨⟨hn₀,?_⟩,Or.inl ?_⟩
  · apply le_trans _ (ha.trans hq)
    exact le_trans (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)) (Nat.le_add_right _ _)
  simp only [dXF,Bool.and_eq_true,Nat.ble_eq]
  refine ⟨⟨⟨⟨⟨⟨hh,hk.trans hm⟩,hc⟩,Nat.mul_pos (by decide) hn₀⟩,hf⟩,hr.1.trans hq⟩,?_⟩
  change _ ≤ l * _ ^ 2 * p.f * (16 * (720000000000000 * count R j g B U) + 27 * m p.v j g p.s G.r G.w * p.f)
  rw [Nat.mul_assoc 27]
  exact hr.2

theorem boxFace.sound (hs : 33*p.v ≤ p.s) (h : boxFace G E V p l R = true) :
    G.g6N E V p l R := by
  apply gUu.fuK.sound _ h
  intro j g hw
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hw
  rcases hw with ⟨⟨⟨hb,hu⟩,hp⟩,hz⟩ | h'
  · exact ⟨boxed.sound hs le_rfl le_rfl hb hu hp hz,boxed.sound hs le_rfl hu hb le_rfl hp hz,
      boxed.sound hs hb le_rfl le_rfl hu hp hz,boxed.sound hs hb hu le_rfl le_rfl hp hz⟩
  exact gUu.fuK.sound (fun _ _ => gUu.aav.sound) h'

theorem boxLoop.sound {L M : gwX} (hc : boxLoop G E V p L M = true) :
    G.g69 E V p L M := by
  simp only [boxLoop,bmB,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩ := hc
  exact ⟨a,b,c,d,e,f,g,boxFace.sound b h,boxFace.sound b i⟩
end pra
end aaa.aeP
end
