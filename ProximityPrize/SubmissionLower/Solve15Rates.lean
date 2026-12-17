import ProximityPrize.SubmissionLower.Proof04Polar
import ProximityPrize.SubmissionLower.Port79_26
import ProximityPrize.SubmissionLower.Port79_28

/-! Allocation 01, §8. Bounds for the three point charges on a rectangle of
shapes. Costs are compared to the sum of the two separately rounded allowances.
All finite comparisons use natural numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

namespace Koala6979.Solve15
noncomputable section

open Part28 (mass supportSize)
open Proof04 (pol4)

def base (b j:ℕ):=286230000000000 * (b + 36*j) / 121
def extra (b j:ℕ):=1500000000000000 * (b + 5*j) / 63
def fee (b j e:ℕ):=base b j + if e ≤ 89 then extra b j else 0

def lam:ℝ:=262144 * 133500 / 179516
def curve (b:ℕ):ℝ:= (b:ℝ)^2 * (2*lam+1)
def sr (b j:ℕ):ℝ:=2*lam*(Part26.q0 b j:ℝ)/4
def rr (b j e:ℕ):ℝ:=2*lam*((Part26.q0 b j:ℝ)+2) / ((e:ℝ)-1)

def graphSize (b j:ℕ):=pol4 ![b,j] ![b,j] ![b,j+1]
def singularSize (b j:ℕ):=pol4 ![b,j+1] ![b,j] ![b-1,j-3]
def companionSize (b j:ℕ):=pol4 ![b,j+1] ![b,j] ![32160,13920]

def wall96 (b:ℕ) : ℕ := 265447009706168+b*319277887589

def edge93 (b:ℕ):ℝ:=min ((↑(b^2:ℕ):ℝ)*curve b) (wall96 b)
def price93 (b j e:ℕ):ℝ:=if e≤89 then sr b j else lam*(Part26.q0 b j:ℝ)/4

def highCost (b j e:ℕ):ℝ:=
  edge93 b + price93 b j e * singularSize b j +
    rr b j e * companionSize b j

def delayed (b j e:ℕ):Prop:=
  10 * 131^3 * ((b+5*j) * (mass - e*supportSize)) ≤ 81 * 101794^5

/-- The lower-graph allowance also works with the factor two of a
direct chart and the full ordinary pair bound for its boundary. -/
def Covers (a i b j:ℕ):Prop:=
  ∀ x y,a ≤ x → i ≤ y → x ≤ b → y ≤ j → y ≤ 3*x →
    edge93 x ≤ base x y ∧
    edge93 x + sr x y * graphSize x y ≤ base x y ∧
    ∀ e,11 ≤ e → delayed x y e → highCost x y e ≤ fee x y e

section Wall

/-- For k = 0 or 1 the first slot can be truncated on each wall. -/
def wall (x y k r:ℕ):= (y-r*x)*(y+k-r*x)^2

private theorem wall_eq (x y k r:ℕ) (hk:k ≤ 1) :
    ((y:ℝ) - r*x) * max ((y:ℝ)+k-r*x) 0 ^ 2 = wall x y k r:=by
  unfold wall
  by_cases h:r*x ≤ y
  · have h' :r*x ≤ y+k:=by omega
    have he: (r:ℝ)*x ≤ (y:ℝ)+k:=by exact_mod_cast h'
    rw [max_eq_left (sub_nonneg.mpr he),Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub h,Nat.cast_sub h',Nat.cast_add,Nat.cast_mul]
  · have h' :y+k ≤ r*x:=by omega
    have he: (y:ℝ)+k ≤ (r:ℝ)*x:=by exact_mod_cast h'
    rw [max_eq_right (sub_nonpos.mpr he),Nat.sub_eq_zero_of_le h']
    simp

private theorem diagonal (v a c:Part23.Caps 2) (form:Proof04.Form 2) :
    Proof04.p₄ v a c form form = 24 * form a * form c * max (form v) 0 ^ 2:=by
  unfold Proof04.p₄
  rcases le_total (form v) 0 with h | h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left h]
    ring

def headTerm (x y k c t w₁ w₂:ℕ):=
  6*((x*t+c*y)*(y+k)^2+2*x*(y+k)*y*t) + 18*t*w₁ + 18*c*w₂

def tailTerm (y k c t w₁ w₂:ℕ):=
  11*y*t*(y+k)^2 + 18*c*w₁ + 9*t*w₂

private theorem polar_eq (x y k c t:ℕ) (hk:k ≤ 1) (hy:y ≤ 3*x) :
    36 * pol4 ![x,y+k] ![x,y] ![c,t] +
      (tailTerm y k c t (wall x y k 1) (wall x y k 2):ℝ) =
      headTerm x y k c t (wall x y k 1) (wall x y k 2):=by
  have h₁:=wall_eq x y k 1 hk
  have h₂:=wall_eq x y k 2 hk
  have h₃:=wall_eq x y k 3 hk
  rw [show wall x y k 3 = 0 by
    unfold wall; rw [Nat.sub_eq_zero_of_le hy,zero_mul]] at h₃
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,one_mul] at h₁ h₂ h₃
  have ax (v w:ℕ):Proof04.axis (0:Fin 2) ![v,w] = (v:ℝ):=rfl
  have ay (v w:ℕ):Proof04.axis (1:Fin 2) ![v,w] = (w:ℝ):=rfl
  unfold pol4 Proof04.combine₄
  simp only [diagonal]
  simp only [Proof04.p₄,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,
    Nat.cast_ofNat,ax,ay,Nat.cast_add]
  have h0: (0:ℝ) ≤ (y:ℝ)+k:=by positivity
  simp only [max_eq_left h0,headTerm,tailTerm,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  rw [← h₁,← h₂]
  linear_combination (((t:ℝ) - 3*c)*2) * h₃

def polBound (a i b j k c t d u:ℕ):ℕ:=
  headTerm b j k d u (wall a j k 1) (wall a j k 2) -
    tailTerm i k c t (wall b i k 1) (wall b i k 2)

private theorem wall_mono {x y a j:ℕ} (ha:a ≤ x) (hj:y ≤ j) (k r:ℕ) :
    wall x y k r ≤ wall a j k r:=by
  unfold wall
  have:=Nat.mul_le_mul_left r ha
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)

variable {a i b j x y:ℕ}

theorem polar_bound (ha:a ≤ x) (hi:i ≤ y) (hb:x ≤ b) (hj:y ≤ j)
    (hy:y ≤ 3*x) {k c t d u z l:ℕ} (hk:k ≤ 1)
    (hc:c ≤ z) (ht:t ≤ l) (hd:z ≤ d) (hu:l ≤ u) :
    36 * pol4 ![x,y+k] ![x,y] ![z,l] ≤ (polBound a i b j k c t d u:ℝ):=by
  have hp:headTerm x y k z l (wall x y k 1) (wall x y k 2) ≤
      headTerm b j k d u (wall a j k 1) (wall a j k 2):=by
    have hw:=wall_mono ha hj k 1
    have hv:=wall_mono ha hj k 2
    unfold headTerm
    gcongr
  have hn:tailTerm i k c t (wall b i k 1) (wall b i k 2) ≤
      tailTerm y k z l (wall x y k 1) (wall x y k 2):=by
    have hw:=wall_mono hb hi k 1
    have hv:=wall_mono hb hi k 2
    unfold tailTerm
    gcongr
  have he:headTerm x y k z l (wall x y k 1) (wall x y k 2) ≤
      polBound a i b j k c t d u + tailTerm y k z l (wall x y k 1) (wall x y k 2):=by
    unfold polBound
    omega
  have h:= (Nat.cast_le (α:=ℝ)).mpr he
  rw [Nat.cast_add,← polar_eq x y k z l hk hy] at h
  exact le_of_add_le_add_right h

end Wall

section Numbers

def den (a i:ℕ):=a * max 1 i
def num (a i:ℕ):=max (32160 * max 1 i) (13920 * a)
def scale (a i:ℕ):=144 * 179516 * den a i
def unitCost (a i b:ℕ):=b*b*144*(2*(262144*133500)+179516)*den a i
def shortCost (a i n:ℕ):=2*(262144*133500)*num a i*n
def longCost (a i n:ℕ):=8*(262144*133500)*(num a i+2*den a i)*n

def edgeBill (a i b:ℕ):=min (b^2*unitCost a i b) (wall96 b*scale a i)
def discCost (a i n:ℕ):=(262144*133500)*num a i*n

def graphBill (a i b j:ℕ):=
  edgeBill a i b +
    shortCost a i (polBound a i b j 0 a (i+1) b (j+1))
def singBill (a i b j e:ℕ):=
  edgeBill a i b +
    (if e≤89 then shortCost else discCost) a i (polBound a i b j 1 (a-1) (i-3) (b-1) (j-3))
def regBill (a i b j:ℕ):=
  longCost a i (polBound a i b j 1 32160 13920 32160 13920)

def Checked (a i b j d:ℕ):Prop:=
  0 < a ∧ 11 ≤ d ∧
  (d = 11 ∨ 81 * 101794^5 < 10 * 131^3 * ((a+5*i)*(mass-(d-1)*supportSize))) ∧
  graphBill a i b j ≤ base a i * scale a i ∧
  singBill a i b j 90 * (max 90 d - 1) + regBill a i b j ≤
    base a i * scale a i * (max 90 d - 1) ∧
  (90 ≤ d ∨ singBill a i b j 11 * (d - 1) + regBill a i b j ≤
    (base a i + extra a i) * scale a i * (d - 1))

variable {a i b j x y d e:ℕ}

private theorem q_bound (h:0 < a) (ha:a ≤ x) (hi:i ≤ y) :
    (Part26.q0 x y:ℝ) * (den a i:ℝ) ≤ num a i:=by
  suffices hh:Part26.q0 x y * (den a i:ℚ) ≤ (num a i:ℚ) by
    exact_mod_cast hh
  have hx: (0:ℚ) < x:=Nat.cast_pos.mpr (h.trans_le ha)
  have hy: (0:ℚ) < (↑(max 1 y:ℕ):ℚ):=Nat.cast_pos.mpr (by omega)
  unfold Part26.q0
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply max_le
  · refine le_trans ?_ (Nat.cast_le.mpr (le_max_left _ _) :
        (↑(32160 * max 1 i:ℕ):ℚ) ≤ num a i)
    rw [div_mul_eq_mul_div,div_le_iff₀ hx,den,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    rw [mul_assoc,mul_comm (↑(max 1 i:ℕ):ℚ)]
    gcongr
  · refine le_trans ?_ (Nat.cast_le.mpr (le_max_right _ _) :
        (↑(13920 * a:ℕ):ℚ) ≤ num a i)
    rw [div_mul_eq_mul_div,div_le_iff₀ hy,den,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    rw [mul_assoc]
    have hm:max 1 i ≤ max 1 y:=max_le_max le_rfl hi
    gcongr

private theorem curve_bound (a i:ℕ) (hb:x ≤ b) :
    (scale a i:ℝ) * curve x ≤ unitCost a i b:=by
  unfold curve unitCost scale lam
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  refine le_trans ?_ (show (x:ℝ)*x*144*(2*(262144*133500)+179516)*(den a i:ℝ) ≤
    (b:ℝ)*b*144*(2*(262144*133500)+179516)*(den a i:ℝ) by gcongr)
  exact le_of_eq (by ring)

private theorem short_bound {n:ℕ} {p:ℝ} (h:0 < a) (ha:a ≤ x) (hi:i ≤ y)
    (hc:36 * p ≤ n) :
    (scale a i:ℝ) * (sr x y * p) ≤ shortCost a i n:=by
  have hq:=q_bound h ha hi
  have hq0: (0:ℝ) ≤ (Part26.q0 x y:ℝ):=by
    exact_mod_cast (show (0:ℚ) ≤ Part26.q0 x y from
      le_trans (by positivity: (0:ℚ) ≤ 32160 / (x:ℚ)) (le_max_left _ _))
  have hp:=mul_le_mul_of_nonneg_left hc
    (mul_nonneg hq0 (Nat.cast_nonneg (α:=ℝ) (den a i)))
  have ht:=hp.trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))
  unfold shortCost scale sr lam
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  linear_combination (2*(262144*133500)) * ht

private theorem disc_bound {n:ℕ} {p:ℝ} (h:0 < a) (ha:a ≤ x) (hi:i ≤ y)
    (hc:36 * p ≤ n) :
    (scale a i:ℝ) * (lam*(Part26.q0 x y:ℝ)/4 * p) ≤ discCost a i n:=by
  have hq:=q_bound h ha hi
  have hq0: (0:ℝ) ≤ (Part26.q0 x y:ℝ):=by
    exact_mod_cast (show (0:ℚ) ≤ Part26.q0 x y from
      le_trans (by positivity: (0:ℚ) ≤ 32160 / (x:ℚ)) (le_max_left _ _))
  have hp:=mul_le_mul_of_nonneg_left hc
    (mul_nonneg hq0 (Nat.cast_nonneg (α:=ℝ) (den a i)))
  have ht:=hp.trans (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _))
  unfold discCost scale lam
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  linear_combination (262144*133500) * ht

private theorem long_bound {n:ℕ} {p:ℝ} (h:0 < a) (ha:a ≤ x) (hi:i ≤ y)
    (he:11 ≤ e) (hc:36 * p ≤ n) :
    (scale a i:ℝ) * (rr x y e * p) * (↑(e-1:ℕ):ℝ) ≤ longCost a i n:=by
  have hq:=q_bound h ha hi
  have hq0: (0:ℝ) ≤ (Part26.q0 x y:ℝ):=by
    exact_mod_cast (show (0:ℚ) ≤ Part26.q0 x y from
      le_trans (by positivity: (0:ℚ) ≤ 32160 / (x:ℚ)) (le_max_left _ _))
  have hq' : ((Part26.q0 x y:ℝ)+2) * (den a i:ℝ) ≤ (num a i:ℝ)+2*(den a i:ℝ):=
    by linarith only [hq]
  have hp:=mul_le_mul_of_nonneg_left hc
    (mul_nonneg (add_nonneg hq0 (by norm_num: (0:ℝ) ≤ 2)) (Nat.cast_nonneg (α:=ℝ) (den a i)))
  have ht:=hp.trans (mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg _))
  have he' : (1:ℝ) < e:=by exact_mod_cast (show 1 < e by omega)
  unfold longCost scale rr lam
  rw [Nat.cast_sub (show 1 ≤ e by omega),Nat.cast_one,
    mul_assoc,mul_right_comm _ p,div_mul_cancel₀ _ (sub_ne_zero.mpr he'.ne')]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination (8*(262144*133500)) * ht

private theorem widen {u v n t:ℕ} (hd:0 < d) (he:d ≤ e)
    (h:u*d + v ≤ n*d) (hnt:n ≤ t):u*e + v ≤ t*e:=by
  have hu:u ≤ t:=by
    have hu' :u*d ≤ n*d:= (Nat.le_add_right _ _).trans h
    exact (Nat.le_of_mul_le_mul_right hu' hd).trans hnt
  have hv:=h.trans (Nat.mul_le_mul_right d hnt)
  have step:=Nat.mul_le_mul_right (e-d) hu
  conv_lhs => lhs; rhs; rw [← Nat.add_sub_of_le he]
  conv_rhs => rhs; rw [← Nat.add_sub_of_le he]
  rw [Nat.mul_add,Nat.mul_add]
  omega

private theorem costCurve {m n:ℕ} (a i:ℕ) (hb:x ≤ b) (hm:m ≤ n) :
    (scale a i:ℝ) * ((m:ℝ)*curve x) ≤ (↑(n*unitCost a i b:ℕ):ℝ):=by
  rw [Nat.cast_mul,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (curve_bound a i hb) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (Nat.cast_nonneg _))

private theorem costEdge (a i:ℕ) (hb:x ≤ b) :
    (scale a i:ℝ) * edge93 x ≤ (edgeBill a i b:ℝ):=by
  rw [edgeBill,Nat.cast_min]
  refine le_min ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans
      (costCurve a i hb (Nat.pow_le_pow_left hb 2))
  · rw [Nat.cast_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have h:wall96 x≤wall96 b:=by unfold wall96; omega
    exact (min_le_right _ _).trans (Nat.cast_le.mpr h)

set_option maxHeartbeats 4500000 in
theorem tile (d:ℕ) (hc:Checked a i b j d):Covers a i b j:=by
  intro x y ha hi hb hj hy
  obtain ⟨ha0,hd,hdelay,hgraph,hbase,hextra⟩:=hc
  have hs: (0:ℝ) < scale a i:=by
    apply Nat.cast_pos.mpr
    have hi' :0 < max 1 i:=by omega
    unfold scale den
    positivity
  have hbfee:base a i ≤ base x y:=by
    unfold base
    exact Nat.div_le_div_right (by omega)
  have hexfee:extra a i ≤ extra x y:=by
    unfold extra
    exact Nat.div_le_div_right (by omega)
  have gl:graphBill a i b j ≤ base x y * scale a i:=
    hgraph.trans (Nat.mul_le_mul_right _ hbfee)
  have gc: (graphBill a i b j:ℝ) ≤ (scale a i:ℝ)*(base x y:ℝ):=by
    rw [mul_comm,← Nat.cast_mul]
    exact Nat.cast_le.mpr gl
  refine ⟨le_of_mul_le_mul_left ?_ hs,le_of_mul_le_mul_left ?_ hs,?_⟩
  · exact (costEdge a i hb).trans ((Nat.cast_le.mpr
      (show edgeBill a i b ≤ graphBill a i b j from Nat.le_add_right _ _)).trans gc)
  · refine le_trans ?_ gc
    rw [mul_add,graphBill,Nat.cast_add]
    refine add_le_add (costEdge a i hb) (short_bound ha0 ha hi ?_)
    have hp:=polar_bound ha hi hb hj hy (by decide:0 ≤ 1) ha
      (Nat.add_le_add_right hi 1) hb (Nat.add_le_add_right hj 1)
    rw [Nat.add_zero] at hp
    unfold graphSize
    exact hp
  intro e he heq
  have hde:d ≤ e:=by
    rcases hdelay with rfl | hlt
    · exact he
    by_contra! bad
    have hp:e * supportSize ≤ (d-1) * supportSize:=
      Nat.mul_le_mul_right _ (by omega)
    apply hlt.not_ge
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show a+5*i ≤ x+5*y by omega)
      (Nat.sub_le_sub_left hp mass))).trans heq
  have he' : (0:ℝ) < (↑(e-1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
  have bill:singBill a i b j e * (e-1) + regBill a i b j ≤
      fee x y e * scale a i * (e-1):=by
    unfold fee singBill
    split_ifs
    · exact widen (by omega:0 < d-1) (by omega)
        (hextra.resolve_left (by omega))
        (Nat.mul_le_mul_right _ (Nat.add_le_add hbfee hexfee))
    · rw [Nat.add_zero]
      exact widen (by omega:0 < max 90 d - 1) (by omega) hbase
        (Nat.mul_le_mul_right _ hbfee)
  have hsing :
      (scale a i:ℝ)*(edge93 x + price93 x y e * singularSize x y) ≤
        singBill a i b j e:=by
    rw [mul_add,singBill,Nat.cast_add]
    refine add_le_add (costEdge a i hb) ?_
    have hp : 36 * singularSize x y ≤
        polBound a i b j 1 (a-1) (i-3) (b-1) (j-3):=
      polar_bound ha hi hb hj hy (le_refl 1)
        (Nat.sub_le_sub_right ha 1) (Nat.sub_le_sub_right hi 3)
        (Nat.sub_le_sub_right hb 1) (Nat.sub_le_sub_right hj 3)
    unfold price93
    split_ifs
    · exact short_bound ha0 ha hi hp
    · exact disc_bound ha0 ha hi hp
  have hreg: (scale a i:ℝ) * (rr x y e * companionSize x y) * (↑(e-1:ℕ):ℝ) ≤
      regBill a i b j:=
    long_bound ha0 ha hi he (polar_bound ha hi hb hj hy (le_refl 1)
      (le_refl 32160) (le_refl 13920) (le_refl 32160) (le_refl 13920))
  apply le_of_mul_le_mul_left _ hs
  apply le_of_mul_le_mul_right _ he'
  rw [highCost,mul_add,add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hsing he'.le) hreg).trans ?_
  rw [mul_comm (scale a i:ℝ) (fee x y e:ℝ)]
  simpa only [Nat.cast_add,Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr bill

theorem vacant (h:3*b < i):Covers a i b j:=by
  intro x y ha hi hb hj hy
  exfalso
  omega

theorem splitB (m:ℕ) (l:Covers a i m j) (r:Covers (m+1) i b j):Covers a i b j:=by
  intro x y ha hi hb hj hy
  rcases le_or_gt x m with hx | hx
  · exact l x y ha hi hx hj hy
  · exact r x y hx hi hb hj hy

theorem splitJ (m:ℕ) (l:Covers a i b m) (r:Covers a (m+1) b j):Covers a i b j:=by
  intro x y ha hi hb hj hy
  rcases le_or_gt y m with hy' | hy'
  · exact l x y ha hi hb hy' hy
  · exact r x y ha hy' hb hj hy

end Numbers


end
end Koala6979.Solve15
