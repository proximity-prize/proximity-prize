/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.AxisBoost89
import ProximityPrize.SubmissionLower.AxisGrades89
import ProximityPrize.SubmissionLower.AxisProjection89
import ProximityPrize.SubmissionLower.AxisQuot89
import ProximityPrize.SubmissionLower.AxisRoot89
import ProximityPrize.SubmissionLower.AxisTwo89
import ProximityPrize.SubmissionLower.AxisSingle89
import ProximityPrize.SubmissionLower.AxisFactor89
import ProximityPrize.SubmissionLower.AxisOwn89
import ProximityPrize.SubmissionLower.Mix87OctCharge
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.R6966ProofNearBook
import ProximityPrize.SubmissionLower.Band78_ShaveS2Core
import ProximityPrize.SubmissionLower.Z6969Pack0096
import ProximityPrize.SubmissionLower.Z6969PoleFast

/- Standalone 179506 packet alternatives. Adapted by the Codex GPT-6 math
lane from the private 69.91 campaign and gunjoh001 8991a39f, d4cc60c3
(Apache-2.0). The import set uses module names shared with Harry0597
258d53c6. All model and agreement assumptions of the final statement are
explicit. See each section for the contributing proofs. -/

/-!
A shorter shift in the ordinary variable. Two consecutive copies may overlap,
but the overlap is divisible by the shift. Dividing leaves a triangle of small
total degree. The proof uses the shift, row and quotient API from gunjoh001
8991a39f-a753-47cb-aeb3-6ecbe7f1583e (Apache-2.0), adapted in the private
math lane. The supplied bound on large rectangles is a separate hypothesis.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Research6966.AxisWitness93
open Research6966.AxisWitness89

open Finset Polynomial Module
open K1_14 (Jet FX)
open K1_14_3 (Surface OrderAt)
open K1_14_2_2_2_1 (jetDegree jetDegree_mul)
open PadeNativeQuotient (axis axis_mul)
open scoped Classical

variable {q : Surface} {b j x y k w : ℕ}

def overlap93 (b j x y w : ℕ) : ℕ :=
  (x+1)*(y+1)*(∑ i ∈ range (j+1), (b+1-w-i))

theorem overlap93_le (V : Submodule FX Jet) (shape : ∀ P ∈ V, Rows P b j x y)
    {L : Jet} (nz : L ≠ 0) (deg : jetDegree L = w) (mult : ∀ P ∈ V, L ∣ P) :
    finrank FX V ≤ overlap93 b j x y w := by
  apply finite_rank_or_zero
  intro fin
  obtain ⟨f,inj,eq⟩ := quotient_map V.subtype V.subtype_injective nz
    (fun p => mult p.val p.property)
  rw [← LinearMap.finrank_range_of_inj inj]
  have small (p : V) (ne : f p ≠ 0) : Rows (f p) (b-w) j x y ∧ w ≤ b := by
    have c := shape p.val p.property
    have he : p.val = L * f p := eq p
    rw [he] at c
    obtain ⟨ct,cn,cx,cy⟩ := c
    rw [jetDegree_mul nz ne,deg] at ct
    rw [natDegree_mul nz ne] at cn
    rw [axis_mul nz ne] at cx cy
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega⟩
  have caps (P : Jet) (mem : P ∈ f.range) : Rows P (b-w) j x y := by
    obtain ⟨p,rfl⟩ := mem
    by_cases ne : f p = 0
    · rw [ne]
      exact Rows.zero
    exact (small p ne).1
  refine grade_bound f.range caps (j+1) le_rfl (fun i => b+1-w-i) ?_
  rintro _ ⟨p,rfl⟩ i _ nn
  have ne : f p ≠ 0 := by intro he; rw [he] at nn; simp at nn
  obtain ⟨c,le⟩ := small p ne
  have z := c.cap i nn
  omega

theorem stretch93 (V : Submodule FX Jet) [Module.Finite FX V]
    (shape : ∀ P ∈ V, Rows P b j x y) (ord : ∀ P ∈ V, OrderAt q P k)
    (w t : ℕ) :
    ∃ U : Submodule FX Jet, Module.Finite FX U ∧
      (t+1)*(finrank FX V - overlap93 b j x y w) ≤ finrank FX U ∧
      (∀ P ∈ U, Rows P (b+t*w) j x y) ∧ (∀ P ∈ U, OrderAt q P k) := by
  obtain ⟨L,nz,c,deg⟩ := shift_old w
  induction t with
  | zero => exact ⟨V,inferInstance,by simp,by simpa using shape,ord⟩
  | succ t ih =>
    obtain ⟨T,fin,dim,cap,ot⟩ := ih
    let f := LinearMap.mulLeft FX L
    have fi : Function.Injective f := fun _ _ h => mul_left_cancel₀ nz h
    let B := T.map f
    have me (P : Jet) (p : P ∈ B) : ∃ Q ∈ T, P = L * Q := by
      obtain ⟨Q,h,rfl⟩ := Submodule.mem_map.mp p
      exact ⟨Q,h,rfl⟩
    letI : Module.Finite FX T := fin
    letI : Module.Finite FX B := by unfold B; infer_instance
    refine ⟨V ⊔ B,inferInstance,?_,?_,?_⟩
    · have shared := overlap93_le (V ⊓ B) (fun P hp => shape P hp.1) nz deg
        (fun P hp => let ⟨Q,_,eq⟩ := me P hp.2; ⟨Q,eq⟩)
      have dd := Submodule.finrank_sup_add_finrank_inf_eq V B
      have db : finrank FX B = finrank FX T :=
        (Submodule.equivMapOfInjective f fi T).finrank_eq.symm
      rw [db] at dd
      rw [Nat.succ_mul]
      by_cases small : finrank FX V ≤ overlap93 b j x y w
      · simp [Nat.sub_eq_zero_of_le small]
      omega
    · intro P h
      obtain ⟨A,hA,D,hD,rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨Q,hQ,rfl⟩ := me _ hD
      exact ((shape A hA).mono (by omega) le_rfl le_rfl le_rfl).add
        ((c.mul (cap Q hQ)).mono (by rw [Nat.succ_mul]; omega) (by omega) (by omega) (by omega))
    · intro P h
      obtain ⟨A,hA,D,hD,rfl⟩ := Submodule.mem_sup.mp h
      obtain ⟨Q,hQ,rfl⟩ := me _ hD
      exact order_add (ord A hA) (order_mul (ot Q hQ) L)

/-- The rank of V is at most the reduced asymptotic cost plus the finite
triangle. The constants a,c may depend on the physical projection. -/
theorem trimmed93 (V : Submodule FX Jet)
    (shape : ∀ P ∈ V, Rows P b j x y) (ord : ∀ P ∈ V, OrderAt q P k)
    (w a c price : ℕ) (le : w ≤ b+1)
    (large : ∀ (B width : ℕ) (U : Submodule FX Jet) [Module.Finite FX U],
      (∀ P ∈ U, Rows P B j width y) → (∀ P ∈ U, OrderAt q P k) →
      finrank FX U ≤ (B+a+1)*(width+c+1)*price) :
    finrank FX V ≤ w*(x+1)*price + overlap93 b j x y w := by
  apply finite_rank_or_zero
  intro fin
  apply Nat.sub_le_iff_le_add.mp
  apply scale_out w (x+1) (b+1-w+a) c
  intro t
  obtain ⟨T,f₁,dim,cap,ot⟩ := stretch93 V shape ord w t
  letI : Module.Finite FX T := f₁
  obtain ⟨R,rn,mR,rd⟩ := shift_seed (x+1)
  have sep (P : Jet) (vp : P ∈ T) (dv : R ∣ P) : P = 0 := by
    by_contra pn
    obtain ⟨A,rfl⟩ := dv
    have z := (cap _ vp).fst
    rw [axis_mul rn (right_ne_zero_of_mul pn),rd] at z
    omega
  obtain ⟨U,f₂,eq,mU,oU⟩ := stretch T cap ot R rn _ _ mR sep t
  letI : Module.Finite FX U := f₂
  simp only [Nat.mul_zero,Nat.add_zero] at mU
  have bound := large _ _ U mU oU
  have left : b+t*w+a+1 = (t+1)*w+(b+1-w+a) := by rw [Nat.succ_mul]; omega
  have right : x+t*(x+1)+c+1 = (t+1)*(x+1)+c := by ring
  rw [left,right,eq] at bound
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ dim).trans bound

#print axioms overlap93_le
#print axioms stretch93
#print axioms trimmed93

end Research6966.AxisWitness93
end

/- The q280 dimensional certificates of gunjoh001 (8991a39f, Apache-2.0)
adapted via AxisNarrow91 to 179506. Codex GPT-6 math lane. Shorten the
ordinary shift by 450, charge its overlap for only 600 orders, and use the
actual ordinary degree left in each fibre coefficient for the twin. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Research6966.AxisNarrow93
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow rectPower rectEvaluated rectDebit)
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open AxisWitness89 (Rows grade_bound col_bound reduced proj proj_zero proj_width proj_rank
  quotient_map done_zero finite_rank_or_zero boost scale_out cut_ground compressed two_slope)
open scoped Classical

variable {q : Surface} {H F : Equation} {P Q : Jet}

section
def envelope : Shape := ⟨2978,4145,900,460000⟩
def plan : Shape := ⟨2953,4104,900,460000⟩
def box (y : ℕ) : Fin 2 → ℕ := ![407601,y]
def area (y : ℕ) : ℕ := 407602 * (y+1)
def budget : ℕ := 876000000
def shortY (d : ℕ) := (50119/d+1)*d-1
def trimWidth : ℕ := 3655
def trimAmt : ℕ := 101475
def cutN : ℕ := 600
def priceY (d : ℕ) := (shortY d + 1)*(budget-cutN*trimAmt)/trimWidth
def bill (d e k i:ℕ) : ℕ :=
  if i<k then (shortY d+1)+d*900-2*d*i-e*(k-i)
  else if i=k then ((shortY d+1)-d*i)*(901-i) else 0
def high (d e k:ℕ) : ℕ := ∑ i ∈ range ((shortY d) / d+1), bill d e k i
def tailBill (d e k t:ℕ) : ℕ :=
  ∑ i ∈ Ico t ((shortY d) / d+1), bill d e k i
/-- Keep the ordinate shrink after native division. The exponent loss and
the amount removed per power can be estimated at opposite endpoints. -/
def low (l r k:ℕ) : ℕ :=
  let t:=k-r
  (52001-t*l)*(∑ i ∈ range (901-t), (4105-7*t-i))
def twin (k:ℕ) : ℕ :=
  ∑ i ∈ range 901, if k ≤ i / 2 + 22 then 4105-i else 0

def e0 (d:ℕ) : ℕ := cond (Nat.ble (2*d) 2180) 2180 (2*d)
def sqTop (d e l:ℕ) : ℕ :=
   let b:=(shortY d+1)+900*d
   (l+1)*(3*b*b+2*d*d*l*(2*l+1))+e*(6*(shortY d+1)*901*l+d*l*(l+1)*(2*l+1))
def sqPaid (d e l:ℕ) : ℕ :=
   let b:=(shortY d+1)+900*d
   (l+1)*(6*d*b*l)+e*(3*((shortY d+1)+901*d)*l*(l+1))

private def discountAt (d e i : ℕ) : ℕ :=
  3 * e * ((shortY d + 1) + 900 * d - 2 * d * i - e)

private def discount (d e l : ℕ) : ℕ := (l + 1) * discountAt d e l

def safeQ (d:ℕ) : Bool :=
  let e:=e0 d
  let l:=(shortY d)/d
  Nat.ble 50119 (shortY d) && Nat.ble (shortY d) 52399 &&
    Nat.ble l cutN && Nat.ble ((shortY d+1)+900*d) (2*d*l+e*(cutN-l)) &&
    Nat.ble (sqTop d e l) (sqPaid d e l + 6*e*(priceY d) + discount d e l)
def safeAll : ℕ → Bool
 | 0 => safeQ 90
 | n+1 => cond (safeQ (91+n)) (safeAll n) false

theorem tested (d:ℕ) (lo:90≤d) (hi:d≤2280) :
    (((50119 ≤ shortY d ∧ shortY d ≤ 52399) ∧ (shortY d)/d ≤ cutN) ∧
      ((shortY d+1)+900*d) ≤ 2*d*((shortY d)/d)+e0 d*(cutN-(shortY d)/d)) ∧ sqTop d (e0 d) ((shortY d) / d) ≤
      sqPaid d (e0 d) ((shortY d) / d) + 6*(e0 d)*(priceY d) + discount d (e0 d) ((shortY d) / d) := by
  have aux (n:ℕ) (ok:safeAll n=true) (cap:d≤90+n) : safeQ d=true := by
    induction n with
    | zero => rw [show d=90 by omega];exact ok
    | succ n ih =>
      rw [safeAll] at ok
      cases h:safeQ (91+n) <;> simp [h] at ok
      by_cases last:d=91+n
      · rw [last];assumption
      exact ih ok (by omega)
  have yes : safeAll 2190 = true := by decide +kernel
  simpa only [safeQ,Bool.and_eq_true,Nat.ble_eq] using aux 2190 yes (by omega)

def term (d e i:ℕ) : ℕ :=
  3*((shortY d+1)+900*d-2*d*i)^2 + (if i=0 then 0 else 6*e*((shortY d+1)-d*i)*(901-i))

theorem maxLevel {d:ℕ} (p:90≤d) : (shortY d) / d ≤ 622 := by
  have h : 50119/d < 557 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have t : shortY d < (50119/d + 1)*d := by
    unfold shortY
    have := Nat.mul_pos (Nat.succ_pos (50119/d)) (show 0 < d by omega)
    exact Nat.sub_lt this (by decide)
  have := (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mpr t
  omega

private theorem telescopes (d e:ℕ) (p:90≤d) (l:ℕ) (cap:l≤(shortY d) / d) :
    (∑ i∈range (l+1), term d e i)+sqPaid d e l=sqTop d e l := by
  induction l with
  | zero => simp [term,sqPaid,sqTop];ring
  | succ l ih =>
    have deg:d*(l+1)≤(shortY d):=by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp cap
    have short:l+1≤901 := le_trans cap ((maxLevel p).trans (by decide))
    have top:2*d*(l+1)≤(shortY d+1)+900*d:=by
      have:=Nat.mul_le_mul_right d ((cap.trans (maxLevel p)))
      nlinarith
    rw [sum_range_succ]
    have prev:=ih (by omega)
    rw [term,if_neg (by omega)]
    unfold sqTop sqPaid at *
    dsimp only at *
    zify [deg,short,top,show d*(l+1)≤(shortY d+1) by omega] at prev ⊢
    linear_combination prev

theorem terms_bound (d:ℕ) (p:90≤d) (hi:d≤2280) :
    ∑ i∈ range ((shortY d) / d+1), term d (e0 d) i ≤
      6*(e0 d)*(priceY d) + discount d (e0 d) ((shortY d) / d) := by
  have eq:=telescopes d (e0 d) p _ le_rfl
  have bound:=(tested d p hi).2
  omega
end

section
theorem source {s : Shape} {y : ℕ} {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {W:ℕ} (a:P ∈ rectEvaluated Crt word s W (box y)) : Rows P s.B s.J 407601 y := by
  have cap := K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W (box y) a)
  have x:= KoalaRect.rectEvaluated_axis Crt word a
  refine ⟨(jetDegree_le ..).mpr (fun j i n=>(cap j i n).1),?_,
    (axis_le ..).mpr (fun j i=>x j i 0), (axis_le ..).mpr (fun j i=>x j i 1)⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  by_contra hn
  exact hj.not_ge (cap j i hn).2.1

theorem retained {s : Shape} {y : ℕ} {h:ℕ} (lhs:0<h) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (geo:Parent q) (pass:TerminalBanks.Pass Crt word 179506 envelope q)
    (fits : TerminalBanks.inside s envelope) (small : s.m*179506<K1.p)
    {W:ℕ} (w:W<s.m*179506)
    (a:P ∈ rectEvaluated Crt word s W (box y)) :
    OrderAt q P (rectPower 179506 h s W) := by
  let r:=(s.m*179506-1-W)/(2*h)
  have eq:rectPower 179506 h s W=r+1:=Nat.add_comm ..
  have can:r+1<K1.p:=by
    have t : r≤s.m*179506-1-W:=Nat.div_le_self ..
    omega
  have cut : W+2*h*r < s.m*179506 := by
    have t:r*(2*h) ≤ s.m*179506-1-W:=Nat.div_mul_le_self ..
    rw [mul_comm (2*h)]
    omega
  rw [eq]
  exact TerminalBanks.retained_order Crt word geo pass
    fits can cut
    (KoalaRect.rectEvaluated_le Crt word s W (box y) a)
end

section
variable {G:Pade.Row SeedField} {b j x y k:ℕ}

theorem small_once (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    {r:ℕ} (hz:2180≤axisDegree H 1) (tiny:52000+900*axis N.poly 1<(r+1)*2180) (sh:Rows P 4104 900 407601 52000)
    (ord:OrderAt q P k) (hard:r<k) : N.poly∣P := by
  apply proj_zero N gp sh.top
  by_contra nz
  have pc: H^k ∣ proj N 900 P :=
    h.2 P 900 k sh.top (by simpa using ord)
  obtain ⟨D0,eq⟩:=pc
  have dn:D0≠0:=right_ne_zero_of_mul (eq ▸ nz)
  have cut := (proj_width N gp sh le_rfl).2.2
  rw [eq,axisDegree_mul (pow_ne_zero _ h.1.primitive.ne_zero) dn,axisDegree_pow h.1.primitive.ne_zero] at cut
  have cost:=Nat.mul_le_mul_left k hz
  omega

theorem power_small (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    {r:ℕ} (hz:2180≤axisDegree H 1) (tiny:52000+900*axis N.poly 1<(r+1)*2180) (sh:Rows P 4104 900 407601 52000)
    (ord:OrderAt q P k) (t:ℕ) (less:t≤k-r) : N.poly^t∣P := by
  induction t with
  | zero=>simp
  | succ t ih=>
    obtain ⟨Q,eq⟩:=ih (by omega)
    by_cases qn:Q=0
    · simp [eq,qn]
    have c := (reduced N gp t sh eq qn).2.2.2
    have d:=small_once N gp h hz tiny (c.mono (Nat.sub_le ..) (Nat.sub_le ..) le_rfl (Nat.sub_le ..))
      (N.remaining_order gp t k eq ord) (by omega)
    rw [eq,pow_succ]
    exact mul_dvd_mul_left _ d

theorem small_cut (N:Native G) (gp:G.primitive) (h:NativeWitnessBank.witnessed N {q} H)
    {l r:ℕ} (hz:2180≤axisDegree H 1) (tiny:52000+900*axis N.poly 1<(r+1)*2180)
    (floor:l≤axis N.poly 1) (grade:7≤G.graphDegree)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P 4104 900 407601 52000)
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ 407602*low l r k := by
  let t:=k-r
  obtain ⟨f,inj,eq⟩:= quotient_map V.subtype V.subtype_injective (pow_ne_zero t N.primitive.ne_zero)
    (fun p=>power_small N gp h hz tiny (shape p.val p.property) (ord p.val p.property) t le_rfl)
  rw [←LinearMap.finrank_range_of_inj inj]
  have fl:=Nat.mul_le_mul_left t floor
  by_cases out:900<t ∨ 52000<t*l
  · have z:∀ Q∈f.range,Q=0 := by
      rintro _ ⟨p,rfl⟩
      by_contra pn
      have d:=(reduced N gp t (shape p.val p.property) (eq p) pn)
      omega
    rw [done_zero z];omega
  have cap:∀ Q∈f.range,Rows Q (4104-7*t) (900-t) 407601 (52000-t*l):=by
    rintro _ ⟨p,rfl⟩
    by_cases pn:f p=0
    · rw [pn];exact Rows.zero
    have m:=(reduced N gp t (shape p.val p.property) (eq p) pn).2.2.2
    have lb:=Nat.mul_le_mul_left t grade
    rw [Nat.mul_comm t 7] at lb
    exact m.mono (by omega) le_rfl le_rfl (by omega)
  change finrank FX f.range ≤ 407602*((52001-t*l)*(∑ i∈range (901-t),(4105-7*t-i)))
  rw [←mul_assoc,show 52001-t*l=52000-t*l+1 by omega]
  refine grade_bound f.range cap (901-t) (by omega) (fun i=>4105-7*t-i) ?_
  rintro _ ⟨p,rfl⟩ i _ nz
  have pn:f p≠0:=by intro he;rw [he] at nz;simp at nz
  have d:=(reduced N gp t (shape p.val p.property) (eq p) pn).2.1
  have lb:=Nat.mul_le_mul_left t grade
  have m:=(cap _ ⟨p,rfl⟩).cap i nz
  omega
end

section
variable {G:Pade.Row SeedField} {b x d e k t:ℕ}
structure Shelf (q:Surface) (V:Submodule FX Jet) (b x d k t:ℕ):Prop where
  shape : ∀ P∈V,Rows P b (900-t) x ((shortY d)-d*t)
  ord : ∀ P∈V, OrderAt q P (k-t)
  capped : ∀ P∈V,P≠0→d*t≤(shortY d)

theorem shrink (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    {V:Submodule FX Jet} (h:Shelf q V b x d k t)
    (Q:Jet) (eq:(N.poly*Q)∈V) (nz:Q≠0) :
    d*(t+1)≤(shortY d) ∧ Rows Q b (900-(t+1)) x ((shortY d)-d*(t+1)) ∧ OrderAt q Q (k-(t+1)) := by
  have cap:=h.capped _ eq (mul_ne_zero N.primitive.ne_zero nz)
  have heq : N.poly*Q=N.poly^1*Q:=by rw [pow_one]
  have z:=reduced N gp 1 (h.shape _ eq) heq nz
  have order:=N.remaining_order gp 1 _ heq (h.ord _ eq)
  simp only [one_mul,dd] at z
  rw [Nat.mul_succ]
  refine ⟨by omega,z.2.2.2.mono (Nat.sub_le ..) (by omega) le_rfl (by omega),?_⟩
  rwa [←Nat.sub_sub]

def wide (N:Native G) (b x:ℕ) : ℕ := (b+900*G.graphDegree+1)*(x+900*axis N.poly 0+1)

set_option backward.isDefEq.respectTransparency true in
private theorem nullity (U:Submodule FX Jet) [Module.Finite FX U] (f:U→ₗ[FX] Equation) :
    finrank FX f.range + finrank FX f.ker = finrank FX U := by
  have ht := LinearMap.finrank_range_add_finrank_ker (K:=FX) (V:=↥U) (V₂:=Equation) f
  exact ht

theorem step (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:90≤d) (ok:t≤(shortY d)/d) (less:t<k)
    {V:Submodule FX Jet} [Module.Finite FX V] (w:Shelf q V b x d k t) :
    ∃ V':Submodule FX Jet, Module.Finite FX V' ∧ Shelf q V' b x d k (t+1) ∧
      finrank FX V ≤ wide N b x * bill d e k t + finrank FX V' := by
  let f:V→ₗ[FX] Equation :=(proj N (900-t)).comp V.subtype
  let ker:f.ker→ₗ[FX] Jet:=V.subtype.comp f.ker.subtype
  have ki : Function.Injective ker:=V.subtype_injective.comp f.ker.subtype_injective
  have dvd (p:f.ker) : N.poly∣ker p :=
    proj_zero N gp (w.shape p.val.val p.val.property).top (LinearMap.mem_ker.mp p.property)
  obtain ⟨g,inj,eq⟩:=quotient_map (V:=↥f.ker) ker ki N.primitive.ne_zero dvd
  have good (Q:Jet) (v:Q∈g.range) (nz:Q≠0) :
      d*(t+1)≤(shortY d) ∧ Rows Q b (900-(t+1)) x ((shortY d)-d*(t+1)) ∧ OrderAt q Q (k-(t+1)) := by
    obtain ⟨p,rfl⟩:= v
    exact shrink N gp dd w _ (by rw [←eq];exact p.val.property) nz

  refine ⟨g.range,inferInstance,⟨?_,?_,fun P p n=>(good P p n).1⟩,?_⟩
  · intro P p
    by_cases pn:P=0
    · rw [pn];exact Rows.zero
    exact (good P p pn).2.1
  · intro P p
    by_cases pn:P=0
    · rw [pn];intro z m _;simp [fibreRow]
    exact (good P p pn).2.2
  · have ln : finrank FX f.range + finrank FX f.ker = finrank FX V :=
      nullity V f
    rw [←ln,LinearMap.finrank_range_of_inj inj]
    apply Nat.add_le_add_right
    have est:=proj_rank N gp h hy (Nat.sub_le ..) V w.shape w.ord
    rw [dd] at est
    have ts:t≤900:=ok.trans ((maxLevel lo).trans (by decide))
    have cap:d*t≤(shortY d):=by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp ok
    have dj:(900-t)*d+t*d=900*d:=by
      rw [←Nat.add_mul,Nat.sub_add_cancel ts]
    have eq:(shortY d)-d*t+(900-t)*d+1-e*(k-t)=bill d e k t:=by
      rw [Nat.mul_comm t d] at dj
      rw [bill,if_pos less,Nat.mul_assoc 2 d t];omega
    rw [eq] at est
    exact est
end

section
variable {G:Pade.Row SeedField} {b x d e k t:ℕ}

theorem count_tail (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:90≤d) {t:ℕ} (ok:t≤k)
    {V:Submodule FX Jet} [Module.Finite FX V] (w:Shelf q V b x d k t) :
    finrank FX V ≤ wide N b x * tailBill d e k t := by
  by_cases live:t≤(shortY d)/d
  · have cut:tailBill d e k t = bill d e k t + tailBill d e k (t+1) :=
      (Finset.sum_eq_sum_Ico_succ_bot (f:=bill d e k) (by omega: t<(shortY d)/d+1))
    rw [cut,mul_add]
    rcases Nat.eq_or_lt_of_le ok with last|next
    · have r:=col_bound V w.shape
      have l:t≤900:=live.trans ((maxLevel lo).trans (by decide))
      have c:d*t≤(shortY d):=by rw [mul_comm];exact (Nat.le_div_iff_mul_le (by omega)).mp live
      have eq:((shortY d)-d*t+1)*(900-t+1) = bill d e k t:=by
        rw [bill,if_neg (by omega),if_pos last]
        congr 1 <;>omega
      rw [eq] at r
      apply le_add_right
      unfold wide
      exact r.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
    · obtain ⟨V',f',w',cost⟩:=step N gp dd h hy lo live next w
      exact cost.trans (Nat.add_le_add_left (count_tail (t:=t+1) (V:=V') N gp dd h hy lo next w') _)
  · have z:∀ P∈V,P=0:=by
      intro P pv
      by_contra pn
      have cap:=w.capped _ pv pn
      rw [mul_comm] at cap
      exact live ((Nat.le_div_iff_mul_le (by omega)).mpr cap)
    rw [done_zero z];omega
termination_by k-t

theorem high_cut {b₀ : ℕ} (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e≤axisDegree H 1)
    (lo:90≤d)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P b₀ 900 407601 (shortY d))
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ (b₀+1)*407602*high d e k := by
  apply finite_rank_or_zero
  intro instanceV
  refine scale_out _ _ (900*G.graphDegree) (900*axis N.poly 0) _ _ ?_
  intro t
  obtain ⟨V',f',dim,sh,good⟩:=boost V shape ord t
  let w:Shelf q V' (b₀+t*(b₀+1)) (407601+t*(407601+1)) d k 0 :=
    ⟨by simpa using sh,good,by simp⟩
  have est:=count_tail N gp dd h hy lo (Nat.zero_le _) w
  rw [←dim]
  simpa only [wide,tailBill,Nat.Ico_zero_eq_range,high,
    show b₀+t*(b₀+1)+900*G.graphDegree+1=(t+1)*(b₀+1)+900*G.graphDegree by ring,
    show 407601+t*(407601+1)+900*axis N.poly 0+1=(t+1)*407602+900*axis N.poly 0 by ring] using est
end

section
private theorem decrement (m e K:ℕ) :
    2*e*(∑ k∈range K,(m-e*(k+1))) + e*(m-e) ≤ m^2 := by
  induction K generalizing m with
  | zero =>
    simp only [sum_range_zero, mul_zero, zero_add, pow_two]
    by_cases hm : e ≤ m
    · exact Nat.mul_le_mul hm (Nat.sub_le ..)
    · simp [Nat.sub_eq_zero_of_le (by omega : m ≤ e)]
  | succ K ih =>
    rw [sum_range_succ']
    have eq (k:ℕ) : m-e*(k+1+1)=m-e-e*(k+1) := by
      rw [Nat.sub_sub];congr 1;ring
    simp only [eq,Nat.zero_add,mul_one]
    have h:=ih (m-e)
    by_cases hm : e ≤ m
    · have hsub := Nat.sub_add_cancel hm
      have hsplit : m - e ≤ e + (m - e - e) := by omega
      have hmul := Nat.mul_le_mul_left e hsplit
      have hsquare : m^2 = (m-e)^2 + 2*e*(m-e) + e^2 := by
        calc
          m^2 = ((m-e)+e)^2 := by rw [hsub]
          _ = _ := by ring
      nlinarith only [h, hmul, hsquare]
    · have hz : m - e = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [hz]

private theorem billBound (d e K i:ℕ) :
    6*e*(∑ k∈range K, bill d e (k+1) i) + discountAt d e i ≤ term d e i := by
  let m:=(shortY d+1)+900*d-2*d*i
  let a:=if i=0 then 0 else ((shortY d+1)-d*i)*(901-i)
  let f (k:ℕ):=if i≤k then m-e*(k+1-i) else 0
  have sm:(∑ k∈range K,bill d e (k+1) i) ≤ (∑ k∈range K,f k)+a:=by
    calc
      _ ≤ ∑ k∈range K,(f k + if k=i-1 then a else 0) := by
        apply sum_le_sum
        intro k _
        unfold f m bill a
        split_ifs <;> first | omega | simp
      _ ≤ _ := by
        rw [sum_add_distrib,sum_ite_eq']
        split <;>omega
  have sf : (2*e)*(∑ k∈range K,f k) + e*(m-e) ≤ m^2 := by
    have grow:(∑ k∈range K,f k)≤(∑ k∈range (i+K),f k) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _=>Nat.zero_le _
    refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ grow) _).trans ?_
    have base:(∑ k∈range i,f k)=0:=by
      apply sum_eq_zero
      intro k hk
      exact if_neg (Nat.not_le_of_lt (mem_range.mp hk))
    have step(k:ℕ):f (i+k)=m-e*(k+1):=by
      unfold f
      rw [if_pos (by omega),show i+k+1-i=k+1 by omega]
    rw [sum_range_add,base,zero_add]
    simp only [step]
    exact decrement _ _ _
  have pay:term d e i=3*m^2+6*e*a:=by unfold term a m;split_ifs <;>ring
  rw [pay]
  change 6*e*(∑ k∈range K, bill d e (k+1) i) + 3*e*(m-e) ≤ _
  have hs := Nat.mul_le_mul_left (6*e) sm
  nlinarith

private theorem discount_le (d e l : ℕ) :
    discount d e l ≤ ∑ i ∈ range (l + 1), discountAt d e i := by
  calc
    _ = ∑ _i ∈ range (l + 1), discountAt d e l := by
      simp [discount, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have he : i ≤ l := Nat.le_of_lt_succ (mem_range.mp hi)
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ he) _) _)

theorem e0_cap (d:ℕ) : 2180 ≤ e0 d ∧ 2*d ≤ e0 d ∧ (e0 d=2180 ∨ e0 d=2*d) := by
  unfold e0
  by_cases h:2*d≤2180
  · rw [Nat.ble_eq_true_of_le h]; simp [h]
  · have ne:Nat.ble (2*d) 2180=false:=by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
    rw [ne];simp;omega

theorem highBound (d K:ℕ) (lo:90≤d) (hi:d≤2280) :
    ∑ k∈range K,high d (e0 d) (k+1) ≤ (priceY d) := by
  have p := (e0_cap d).1
  apply Nat.le_of_mul_le_mul_left _ (show 0<6*e0 d by omega)
  simp only [high]
  rw [sum_comm,mul_sum]
  have bills := sum_le_sum (s := range ((shortY d) / d + 1)) fun i _ => billBound d (e0 d) K i
  rw [sum_add_distrib] at bills
  have saved := discount_le d (e0 d) ((shortY d) / d)
  have available := terms_bound d lo hi
  omega
end

section
open HelperWindowGrouping (sumCount sumCount_eq)
open Mix86 (tail tail_le)

private def lowFast (l r i:ℕ) : ℕ :=
  let t:=i+1-r
  (52001-t*l)*Mix86.tail (4105-7*t) (901-t) 0 0 0 0

private theorem lowOne (l r i:ℕ) : low l r (i+1) ≤ lowFast l r i := by
  let t:=i+1-r
  have est:=Mix86.tail_le (4105-7*t) (901-t) 0 0 0 0 le_rfl
  simp only [zero_mul,Nat.sub_zero] at est
  exact Nat.mul_le_mul_left _ est

theorem lowBound (l r:ℕ) (pair:(l=0 ∧ r=44) ∨ (l=52 ∧ r=61)) :
    ∑ k∈range 1021, low l r (k+1) ≤ 52001*879000000 := by
  have est : sumCount (lowFast l r) 1021 ≤ 52001*879000000 := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  rw [sumCount_eq] at est
  exact (sum_le_sum (fun k _=>lowOne l r k)).trans est

private theorem count_yes (n k c:ℕ) :
    (∑ i∈range k, if i+1≤n then c else 0) ≤ n*c := by
  have cut:(∑ i∈range (min n k), if i+1≤n then c else 0)=
      (∑ i∈range k, if i+1≤n then c else 0):=by
    apply sum_subset (range_mono (min_le_right ..))
    intro i hi skip
    simp only [mem_range] at hi skip
    rw [if_neg (by omega)]
  rw [←cut]
  calc
    _ ≤ ∑ _i∈range (min n k), c := sum_le_sum fun _ _=>by split <;>omega
    _ = min n k *c := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (min_le_left ..)

theorem twinBound : ∑ k∈range 1021,twin (k+1) ≤ 782110585 := by
  have est : sumCount (fun i=>(i/2+22)*(4105-i)) 901 ≤ 782110585 := by decide +kernel
  rw [sumCount_eq] at est
  simp only [twin]
  rw [sum_comm]
  exact (sum_le_sum fun i _=>count_yes (i/2+22) 1021 (4105-i)).trans est

/-- The last possible layer gives the largest
order at which a coefficient can survive. -/
private theorem no_high {d k:ℕ} (lo:90≤d) (hi:d≤2280) (past:cutN<k) :
    high d (e0 d) k = 0 := by
  let l := (shortY d)/d
  have lc : l ≤ cutN := (tested d lo hi).1.1.2
  have atEnd : (shortY d+1)+900*d ≤ 2*d*l + e0 d*(cutN-l) := (tested d lo hi).1.2
  have de := (e0_cap d).2.1
  apply Finset.sum_eq_zero
  intro i mem
  have il : i≤l := Nat.le_of_lt_succ (mem_range.mp mem)
  have ik : i<k := by omega
  rw [bill,if_pos ik]
  have aux : 2*d*l + e0 d*(cutN-l) ≤ 2*d*i + e0 d*(k-i) := by
    have mov := Nat.mul_le_mul_right (l-i) de
    have split : l-i+i=l := Nat.sub_add_cancel il
    have one := congrArg (fun z => 2*d*z) split
    have two := congrArg (fun z => e0 d*z) (show (l-i)+(cutN-l)=cutN-i by omega)
    have three := Nat.mul_le_mul_left (e0 d) (Nat.sub_le_sub_right past.le i)
    simp only [mul_add] at one two
    omega
  omega

def shiftBill (d k:ℕ) : ℕ :=
  trimWidth * high d (e0 d) k + if k ≤ cutN then (shortY d+1)*trimAmt else 0

private theorem overlap_sum :
    (∑ i ∈ range (900+1), (4104+1-trimWidth-i)) = trimAmt := by
  have t : sumCount (fun i => 4104+1-trimWidth-i) 901 = trimAmt := by decide +kernel
  rw [sumCount_eq] at t
  exact t

theorem shift_cut {G:Pade.Row SeedField} {d k:ℕ}
    (N:Native G) (gp:G.primitive) (dd:axis N.poly 1=d)
    (h:NativeWitnessBank.witnessed N {q} H) (hy:e0 d≤axisDegree H 1)
    (lo:90≤d) (hi:d≤2280)
    (V:Submodule FX Jet) (shape:∀ P∈V,Rows P 4104 900 407601 (shortY d))
    (ord:∀ P∈V,OrderAt q P k) :
    finrank FX V ≤ 407602*shiftBill d k := by
  by_cases active:k≤cutN
  · have large (B width:ℕ) (U:Submodule FX Jet) [Module.Finite FX U]
        (sh:∀ P∈U,Rows P B 900 width (shortY d)) (good:∀ P∈U,OrderAt q P k) :
        finrank FX U ≤ (B+900*G.graphDegree+1)*(width+900*axis N.poly 0+1)*high d (e0 d) k := by
      let w : Shelf q U B width d k 0 := ⟨by simpa using sh,good,by simp⟩
      have est := count_tail N gp dd h hy lo (Nat.zero_le _) w
      simpa only [wide,tailBill,Nat.Ico_zero_eq_range,high] using est
    have est := AxisWitness93.trimmed93 V shape ord trimWidth (900*G.graphDegree)
      (900*axis N.poly 0) (high d (e0 d) k) (by decide) large
    rw [AxisWitness93.overlap93,overlap_sum] at est
    apply est.trans
    rw [shiftBill,if_pos active]
    exact le_of_eq (by ring)
  · have est := high_cut N gp dd h hy lo V shape ord
    rw [no_high lo hi (by omega : cutN<k),mul_zero] at est
    exact est.trans (Nat.zero_le _)

theorem shift_bound (d:ℕ) (lo:90≤d) (hi:d≤2280) :
    (∑ k∈range 1021,shiftBill d (k+1)) ≤ (shortY d+1)*budget := by
  simp only [shiftBill,sum_add_distrib,←mul_sum]
  have val : trimWidth * priceY d ≤ (shortY d+1)*(budget-cutN*trimAmt) := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have part := (Nat.mul_le_mul_left trimWidth (highBound d 1021 lo hi)).trans val
  have extra := count_yes cutN 1021 ((shortY d+1)*trimAmt)
  refine (Nat.add_le_add part extra).trans ?_
  rw [show cutN*((shortY d+1)*trimAmt) = (shortY d+1)*(cutN*trimAmt) by ring,
    ←Nat.mul_add,Nat.sub_add_cancel (by decide : cutN*trimAmt≤budget)]

#print axioms shift_cut
#print axioms shift_bound
end

section
open SpreadInterval (D maxOrder)
open HelperWindowPrefix (volume)
open _root_.Research6969

open SpreadBucket (raw slope raw_affine affine_pos)
private theorem endcheck {s:Shape} {A nodes moment lo hi h sum:ℕ} {U:Fin 2→ℕ}
    (left:lo≤h) (right:h≤hi) (lastHeight:hi≤131071) (full:s.B*(131071-lo)≤s.m*A)
    (first:rectDebit lo nodes moment U+KoalaRect.area U*(2*lo)*sum<KoalaRect.area U*raw s A lo)
    (last:rectDebit hi nodes moment U+KoalaRect.area U*(2*hi)*sum<KoalaRect.area U*raw s A hi) :
    rectDebit h nodes moment U+KoalaRect.area U*(2*h)*sum<KoalaRect.area U*raw s A h := by
  let B:=(U 0+U 1+2)*moment+2*KoalaRect.area U*sum
  have charge (t:ℕ) : rectDebit t nodes moment U+KoalaRect.area U*(2*t)*sum=KoalaRect.area U*nodes+t*B := by
    unfold rectDebit B;ring
  have supply (t:ℕ) (l:lo≤t) (r:t≤hi) : KoalaRect.area U*raw s A t =
      KoalaRect.area U*raw s A lo+(t-lo)*(KoalaRect.area U*slope s) := by
    rw [raw_affine l (r.trans lastHeight) full];ring
  rw [charge] at first
  rw [charge,supply hi (left.trans right) le_rfl] at last
  have core:=affine_pos left right first last
  change rectDebit h nodes moment U+KoalaRect.area U*(2*h)*sum<KoalaRect.area U*raw s A h
  rwa [charge,supply h left right]

def nodes : ℕ := 780113223614464
def moment : ℕ := 7866172868362
private theorem nodes_ok : P1_7_1.nodeRows plan ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows plan (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (plan.m - 2*plan.J) plan.J = 6 * nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_ok : P1_7_1.groupedPoleMoment plan.B plan.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)


theorem first (y : ℕ) (hy : 50119 ≤ y) :
    rectDebit 2412 nodes moment (box y) + area y*(2*2412)*budget <
      area y*volume (plan.m*179506) plan.B plan.J (D-2412) := by
  rw [show volume (plan.m*179506) plan.B plan.J (D-2412) =
    784810783564900 by decide +kernel]
  change 407602*(y+1)*nodes + 2412*(407601+y+2)*moment +
    area y*(2*2412)*budget < area y*784810783564900
  unfold nodes moment area budget
  omega

theorem last (y : ℕ) (hy : 50119 ≤ y) :
    rectDebit 2669 nodes moment (box y) + area y*(2*2669)*budget <
      area y*volume (plan.m*179506) plan.B plan.J (D-2669) := by
  rw [show volume (plan.m*179506) plan.B plan.J (D-2669) =
    786730069230670 by decide +kernel]
  change 407602*(y+1)*nodes + 2669*(407601+y+2)*moment +
    area y*(2*2669)*budget < area y*786730069230670
  unfold nodes moment area budget
  omega

theorem charged {s : Shape} {nodes moment K : ℕ} (y charge : ℕ) (yu : y ≤ 52399)
    (axes : s.U = 460000) (fits : TerminalBanks.inside s envelope)
    (scalar : s.m*179506 < K1.p) (kcap : maxOrder s 34 = K)
    (nodeCap : P1_7_1.nodeRows s ≤ nodes) (poleCap : P1_7_1.groupedPoleMoment s.B s.J ≤ moment)
    {lo h : ℕ}
    (pos : 0 < lo) (left : lo ≤ h) (right : h ≤ 2669)
    (full : s.B*(D-lo) ≤ s.m*179506)
    (first : rectDebit lo nodes moment (box y) + area y*(2*lo)*charge <
      area y*volume (s.m*179506) s.B s.J (D-lo))
    (last : rectDebit 2669 nodes moment (box y) + area y*(2*2669)*charge <
      area y*volume (s.m*179506) s.B s.J (D-2669))
    {Dt:PoleData h} (Crt:CRTLift Dt) (word:K1.I→L)
    (geo:Parent q) (pass:TerminalBanks.Pass Crt word 179506 envelope q)
    (prod:ProjectedProduct {q} H) (deg:34≤H.natDegree)
    (scale:ℕ) (price:ℕ→ℕ)
    (live:∀ W<s.m*179506, rectPower 179506 h s W ≤ K →
      finrank FX (rectEvaluated Crt word s W (box y)) ≤ scale*price (rectPower 179506 h s W))
    (account:scale*(∑ k∈range K,price (k+1)) ≤ area y*charge):False := by
  let A:=179506
  let U:=box y
  let e:=34
  let f:=H
  let hi:=2669
  have hp:0<h:=by omega
  have hl:h≤131070:=by omega
  have hc:h<K1.p:=by change h<2130706433;omega
  have ep:0<e:=by decide
  have top:0<s.m*A:=Nat.mul_pos fits.1 (by decide)
  have small:s.m*A<K1.p:=scalar
  have hbox:U 0+U 1≤s.U:=by rw [axes]; change 407601+y ≤ 460000; omega
  have bs:s.B<K1.p:=fits.2.1.trans_lt (by decide)
  have wide:s.B*(D-lo)≤s.m*A:=full
  have width:s.B*(D-h)≤s.m*A:=(Nat.mul_le_mul_left _ (Nat.sub_le_sub_left left D)).trans wide
  have narrow:s.J<D-hi:=fits.2.2.1.trans_lt (by decide)
  have hiD:hi<D:=by decide
  have geoA:∀ p∈({q}:Finset Surface),Parent p:=by simpa using geo
  have passA:∀ p∈({q}:Finset Surface),TerminalBanks.Pass Crt word A envelope p:=by simpa using pass
  let N:=s.m*A
  have recover:N-1+1=N:=Nat.sub_add_cancel (show 1 ≤ N from top)
  have shapeWidth:K1_14_1.rawWidthCond h s (N-1) := by
    intro q hq j _
    rw [recover]
    exact (Nat.mul_le_mul_right _ hq).trans (width.trans (by dsimp [N];omega))
  have floor:=KoalaRect.rectRankFloor hp hl hc Crt word s (N-1) U hbox bs shapeWidth nodeCap poleCap
  rw [recover] at floor

  let F:=fun W=>finrank FX (rectEvaluated Crt word s W U)
  have far (W:ℕ) (inside:W<s.m*A) (past:maxOrder s e<rectPower A h s W) : F W=0 := by
    have bounded : finrank FX (rectEvaluated Crt word s W U) ≤ KoalaRect.rectCapacity A h s e U (fun _=>0) W := by
      apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ prod.primitive.ne_zero deg (by omega) ep
      · intro P hP;exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U hP)
      · intro P hP;exact KoalaRect.rectEvaluated_axis Crt word hP
      · intro P hP hn;exact P0_10_1.leading_bound hp hl Crt word s W P (KoalaRect.rectEvaluated_le Crt word s W U hP) hn
      · intro P hP hn
        exact KoalaRect.rectDivides hp Crt word A s U small geoA (fun q hq=>passA q hq s fits) prod inside hP hn
      · intro z
        simpa [KoalaRect.rectSlots,KoalaRect.area] using
          KoalaRect.rectSlots_antitone U (KoalaRect.axisDegree f) (Nat.zero_le z)
    rw [SpreadWindow.rect_zero A h e W s U (by omega) ep past] at bounded
    exact Nat.eq_zero_of_le_zero bounded

  rw [show maxOrder s e = K from kcap] at far
  have estimate:=SpreadBucket.sum_by_order (s:=s) (A:=A) (K:=K) (scale:=scale) hp F price live far
  have cap:∑ W∈range (s.m*A), F W ≤ area y*(2*h)*charge := by
    refine estimate.trans ?_
    rw [mul_right_comm scale,mul_right_comm (area y)]
    exact Nat.mul_le_mul_right _ account
  have rlo : volume (s.m*A) s.B s.J (D-lo) = raw s A lo := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))]
    simp only [raw,D,Nat.mul_comm (131071-lo)]
  have rhi : volume (s.m*A) s.B s.J (D-hi) = raw s A hi := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ narrow]
    simp only [raw,Nat.mul_comm (D-hi)]
  rw [rlo] at first
  rw [rhi] at last
  have first' : rectDebit lo nodes moment U + KoalaRect.area U*(2*lo)*charge <
      KoalaRect.area U*raw s A lo := first
  have last' : rectDebit hi nodes moment U + KoalaRect.area U*(2*hi)*charge <
      KoalaRect.area U*raw s A hi := last
  have contra := endcheck left right hiD.le wide first' last'
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)) contra
end

section
theorem multiple {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q r : Surface} (geo : Parent q) (geo' : Parent r)
    (pass : TerminalBanks.Pass Crt word 179506 envelope q)
    (pass' : TerminalBanks.Pass Crt word 179506 envelope r)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible (H.map (algebraMap K1_14.Seeds SeedField)))
    (de : 34 ≤ H.natDegree) (hz : 2180 ≤ KoalaRect.axisDegree H 1)
    {y v w : SeedClosure} (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y w)
    (neq : v ≠ w) : False := by
  refine charged (s:=plan) (K:=1021) 50119 782110585 (by decide) (by decide)
    (by unfold TerminalBanks.inside; decide) (by decide) (by decide)
    nodes_ok pole_ok (by decide) lo hi
    (by decide) (by decide +kernel) (by decide +kernel)
    Crt word geo pass prod de (area 50119) twin ?_ (Nat.mul_le_mul_left _ twinBound)
  intro W win _
  let k := rectPower 179506 h plan W
  let V := rectEvaluated Crt word plan W (box 50119)
  have shape (P:Jet) (m:P∈V) := source (s:=plan) Crt word m
  refine grade_bound V shape 901 le_rfl (fun i=>if k ≤ i / 2 +22 then 4105-i else 0) ?_
  intro P pv i cap nz
  have pay : H^(k-i/2) ∣ P.coeff i :=
    two_slope prod irr hit bad neq (retained (by omega) Crt word geo pass (by unfold TerminalBanks.inside; decide) (by decide) win pv)
      (retained (by omega) Crt word geo' pass' (by unfold TerminalBanks.inside; decide) (by decide) win pv) i cap
  obtain ⟨R,t⟩:=pay
  have rn : R≠0:=right_ne_zero_of_mul (t ▸ nz)
  have hc : axisDegree (P.coeff i) 1 ≤ 50119 := (shape P pv).axcap i 1
  rw [t,axisDegree_mul (pow_ne_zero _ prod.primitive.ne_zero) rn,axisDegree_pow prod.primitive.ne_zero] at hc
  have est:=Nat.mul_le_mul_left (k-i/2) hz
  have c := (shape P pv).cap i nz
  rw [if_pos (by omega)]
  change (P.coeff i).natDegree + i ≤ 4104 at c
  omega
end

section
theorem single {h : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {q : Surface} (geo : Parent q)
    (pass : TerminalBanks.Pass Crt word 179506 envelope q)
    {H : Equation} (prod : ProjectedProduct {q} H)
    (irr : Irreducible H) (de : 34 ≤ H.natDegree)
    (hz : 2180 ≤ KoalaRect.axisDegree H 1) (hm : KoalaRect.axisDegree H 1 ≤ 4560)
    {G : Pade.Row SeedField} (gp : G.primitive) (N : Native G)
    (owner : N.poly ∈ q.asIdeal) :
    ∃ G' : Pade.Row SeedField, G'.primitive ∧ G'.graphDegree ≤ 6 ∧
      ∃ N' : Native G', N'.poly ∈ q.asIdeal := by
  obtain ⟨G',pp,N',own,dd⟩:=compressed geo prod N gp owner (by omega)
  by_cases small:G'.graphDegree ≤ 6
  · exact ⟨G',pp,small,N',own⟩
  exfalso
  obtain ⟨F,witness⟩:=NativeWitnessBank.exists_witnessed N' pp
    (Finset.singleton_nonempty q) (by simpa using geo) (by simpa using own)
  have assoc : Associated F H := by
    have d : H ∣ F := cut_ground prod (witness.1.vanishes q (mem_singleton_self _))
    have r : F ∣ H := cut_ground witness.1 (prod.vanishes q (mem_singleton_self _))
    exact associated_of_dvd_dvd r d
  have wh:NativeWitnessBank.witnessed N' {q} H := by
    refine ⟨prod,?_⟩
    intro P j k cap ord
    exact assoc.symm.pow_pow.dvd.trans (witness.2 P j k cap ord)
  by_cases flat:axis N'.poly 1≤90
  · obtain ⟨l,r,tiny,fl,pair⟩ : ∃ l r:ℕ,
        52000+900*axis N'.poly 1<(r+1)*2180 ∧ l≤axis N'.poly 1 ∧
        ((l=0 ∧ r=44) ∨ (l=52 ∧ r=61)) := by
      by_cases sh:axis N'.poly 1≤51
      · exact ⟨0,44,by omega,by omega,Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨52,61,by omega,by omega,Or.inr ⟨rfl,rfl⟩⟩
    refine charged (s:=plan) (K:=1021) 52000 879000000 (by decide) (by decide)
      (by unfold TerminalBanks.inside; decide) (by decide) (by decide)
      nodes_ok pole_ok (by decide) lo hi (by decide) (by decide +kernel) (by decide +kernel)
      Crt word geo pass prod de 407602 (low l r) ?_ ?_
    · intro W win _
      exact small_cut N' pp wh hz tiny fl (by omega) _
        (fun P p=>source Crt word p)
        (fun P p=>retained (by omega) Crt word geo pass
          (by unfold TerminalBanks.inside; decide) (by decide) win p)
    · unfold area
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (lowBound l r pair)
  · let d:=axis N'.poly 1
    have level:e0 d≤axisDegree H 1:=by
      rcases (e0_cap d).2.2 with a|a
      · rwa [a]
      · rw [a];exact dd
    have low:90≤d:=by unfold d;omega
    have upper : d ≤ 2280 := by unfold d;omega
    have yh := (tested d low upper).1.1.1
    refine charged (s:=plan) (K:=1021) (shortY d) budget yh.2 (by decide)
      (by unfold TerminalBanks.inside; decide) (by decide) (by decide)
      nodes_ok pole_ok (by decide) lo hi (by decide)
      (first _ yh.1) (last _ yh.1)
      Crt word geo pass prod de 407602 (shiftBill d) ?_ ?_
    · intro W win _
      exact shift_cut N' pp rfl wh level low upper _ (fun P p=>source Crt word p)
        (fun P p=>retained (by omega) Crt word geo pass
          (by unfold TerminalBanks.inside; decide) (by decide) win p)
    · unfold area
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (shift_bound d low upper)
end

#print axioms multiple
#print axioms single

end Research6966.AxisNarrow93
end


/- The charged-block and graph transport steps adapt Mix87OctCharge and
R6966ProofPadeCutoff from gunjoh001's Apache-2.0 submission. Codex GPT-6,
math lane. Use two independent families of contacts in one enlarged box.
No relation between these two families, even on their intersection, is needed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option maxSynthPendingDepth 24
namespace Research6966.OctSlice93
open Finset Polynomial Module
open K1_14 (Shape L FX)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedClosure ProjectedProduct)
open KoalaRect (rectPower rectEvaluated)
open SpreadInterval (D maxOrder upperBox)
open HelperWindowPrefix (volume)
open Research6969.PhysicalWindow.Fast (mn mn_eq lp)
open PadeRank (Plane box)
open ZSpreadFast
open scoped Polynomial
noncomputable section

def price (s:Shape) (A e a n hi k:ℕ) : ℕ :=
  let b := upperBox s.B s.J (s.m*A) hi k
  min (SpreadWindow.lex b s.J e k)
      (SpreadWindow.size b s.J - SpreadGain.lower b s.J a n k)

def priceF (m B J A e a n hi k:ℕ) : ℕ :=
  let b := mn B (Nat.div (Nat.add (upF (Nat.mul m A) hi k) J) (Nat.sub 131071 hi))
  mn (lexF b J e k) (Nat.sub (sizeF b J) (lowerF b J a n k))

def totalF (m B J A e a n hi:ℕ) : ℕ :=
  lp (fun r => priceF m B J A e a n hi (Nat.add r 1)) (Nat.add (Nat.add J (Nat.div B e)) 1)

theorem total_eq (s:Shape) (A e a n hi:ℕ) :
    totalF s.m s.B s.J A e a n hi = ∑ r ∈ range (maxOrder s e), price s A e a n hi (r+1) := by
  have same (k:ℕ) : priceF s.m s.B s.J A e a n hi k = price s A e a n hi k := by
    simp only [priceF, price, upperBox, SpreadInterval.upperCut, upF, Nat.add_eq,
      Nat.sub_eq, Nat.mul_eq, nat_div_eq, mn_eq, lexF_eq, sizeF_eq, lowerF_eq, D]
  exact (Research6969.PhysicalWindow.Fast.rec_eq
    (fun r => priceF s.m s.B s.J A e a n hi (Nat.add r 1))
    (fun r => price s A e a n hi (r+1)) (fun k => same (k+1)) (maxOrder s e)).trans (HelperWindowGrouping.sumCount_eq _ _)

private theorem positions_le (b j:ℕ) :
    (PadeRank.positions (b+1) (j+1)).card ≤ SpreadWindow.size b j := by
  rw [← PadeRank.box_dimension (K:=SeedClosure),SpreadWindow.size_eq]
  simpa only [card_empty,Nat.zero_mul,Nat.sub_zero] using
    (Mix86.rank_bound (box SeedClosure (b+1) (j+1)) (b+1) (j+1) 0 0 ∅ ∅ (fun _=>0)
      (by simp) le_rfl (by simp) (by simp))

theorem slice_bound {h A:ℕ} (hp:0<h) (hl:h≤131070)
    {Dta:PoleData h} (Crt:CRTLift Dta) (word:K1.I→L)
    {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (small:s.m*A<K1.p)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    (T:Finset SeedClosure) (w:SeedClosure→SeedClosure)
    (allPts:∀ y∈T,∃ q∈parents,K1_14_3.OnSeedFibre q y (w y))
    (ys:Finset SeedClosure) (v:SeedClosure→SeedClosure)
    {G:Pade.Row SeedClosure} (gp:G.primitive)
    (onS:∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y=0)
    (ap:1≤G.graphDegree) (hi W:ℕ) (upper:h≤hi) (hiD:hi<D)
    (win:W<s.m*A) (paid:2*D*rectPower A h s W<s.m*A) :
    finrank FX (rectEvaluated Crt word s W U) ≤ Oct86.area s.U U *
      price s A T.card G.graphDegree ys.card hi (rectPower A h s W) := by
  let k := rectPower A h s W
  let r := (s.m*A-1-W)/(2*h)
  have kr : k=r+1:=Nat.add_comm ..
  have above : W+2*h*(k-1)<s.m*A := by
    have d:=Nat.div_mul_le_self (s.m*A-1-W) (2*h)
    rw [kr,Nat.add_sub_cancel,Nat.mul_comm (2*h) r]
    have : r*(2*h) ≤ s.m*A-1-W := d
    omega
  have can : r+1<K1.p := by
    have t : r≤s.m*A-1-W:=Nat.div_le_self ..
    omega
  let b := upperBox s.B s.J (s.m*A) hi k
  let q := min s.B ((W+s.J)/(D-h))
  have wp : 0<D-h:=by omega
  have wip : 0<D-hi:=by omega
  have cash : q*(D-h)≤W+s.J:=(Nat.le_div_iff_mul_le wp).mp (min_le_right ..)
  have qb : q≤b:=le_min (min_le_left ..)
    ((Nat.le_div_iff_mul_le wip).mpr (SpreadInterval.cash_bound paid hiD upper above cash))

  let V:=PadeBankRank.rows Crt word s W U
  have sub : V ≤ box SeedClosure (b+1) (s.J+1) := by
    have le : V ≤ box SeedClosure (q+1) (s.J+1):=PadeFiltered.rows_weighted_degree hp hl Crt word s U
    intro P hP l i out
    apply le hP
    intro pos
    apply out
    simp [PadeRank.positions] at pos ⊢
    omega
  have contact {y z:SeedClosure} (hit:∃ u∈parents,K1_14_3.OnSeedFibre u y z) :
      ∀ Q∈V,Q∈TerminalProjection.fibrePoint y z^k := by
    rw [kr]
    rw [kr,Nat.add_sub_cancel] at above
    exact PadeBankRank.rows_contact Crt word U fits can above geo pass hit
  apply (Mix87Oct.bank_dimension Crt word s W U).trans
  rw [Nat.mul_comm]
  apply Nat.mul_le_mul_left
  apply le_min
  · have t := Mix86.rank_bound V (b+1) (s.J+1) k 0 T ∅ w (by simp) sub
      (fun Q hQ y hy => contact (allPts y hy) Q hQ) (by simp)
    apply le_trans _ (SpreadWindow.lex_ge b s.J T.card k)
    simpa only [card_empty,Nat.zero_mul,Nat.sub_zero,Nat.mul_comm T.card] using t
  · have g := PadeRank.gain_bound gp ys v (fun y hy => (onS y hy).2) k (b+1) (s.J+1) V sub
      (fun Q hQ y hy => contact (onS y hy).1 Q hQ)
    have bound := (Nat.add_le_add_left (SpreadGain.lower_le b b s.J G.graphDegree ys.card k ap le_rfl)
      (finrank SeedClosure V)).trans (g.trans (positions_le b s.J))
    exact Nat.le_sub_of_add_le bound

private theorem independent {parents:Finset Surface} (ne:parents.Nonempty)
    (geo:∀ q∈parents,Parent q) {f:K1_14.Equation} (pf:ProjectedProduct parents f)
    {e:ℕ} (deg:e≤f.natDegree) :
    ∃ T:Finset SeedClosure,∃ w:SeedClosure→SeedClosure,
      T.card=e ∧ ∀ y∈T,∃ q∈parents,K1_14_3.OnSeedFibre q y (w y) := by
  classical
  obtain ⟨g,S,v,pg,sz,pts⟩ := Pade.Native.projected_sheets parents ne geo
  have cover : e ≤ S.card := deg.trans_eq ((NearTerminal.same_degree pf pg).trans sz.symm)
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq cover
  let emb:Pade.Native.Sep→+*SeedClosure:=(separableClosure K1_14_3.SeedField SeedClosure).val.toRingHom
  let slope (z:SeedClosure):=if H:∃ y∈T,emb y=z then emb (v H.choose) else 0
  refine ⟨T.image emb,slope,(card_image_of_injective _ emb.injective).trans size,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
  have H:∃ x∈T,emb x=emb z:=⟨z,hz,rfl⟩
  simp only [slope,dite_eq_left H,emb.injective H.choose_spec.2]
  exact (Pade.Native.sheets_iff ..).mp (pts z (sub hz))

open SpreadBucket (raw slope raw_affine affine_pos)
private theorem endcheck {s:Shape} {A nodes moment lo hi h sum:ℕ} {U:Fin 2→ℕ}
    (left:lo≤h) (right:h≤hi) (lastHeight:hi≤131071) (full:s.B*(131071-lo)≤s.m*A)
    (first:Oct86.rectDebit s.U lo nodes moment U+Oct86.area s.U U*(2*lo)*sum<Oct86.area s.U U*raw s A lo)
    (last:Oct86.rectDebit s.U hi nodes moment U+Oct86.area s.U U*(2*hi)*sum<Oct86.area s.U U*raw s A hi) :
    Oct86.rectDebit s.U h nodes moment U+Oct86.area s.U U*(2*h)*sum<Oct86.area s.U U*raw s A h := by
  let B:=(U 0+U 1+2)*moment+2*Oct86.area s.U U*sum
  have charge (t:ℕ) : Oct86.rectDebit s.U t nodes moment U+Oct86.area s.U U*(2*t)*sum=Oct86.area s.U U*nodes+t*B := by
    unfold Oct86.rectDebit B;ring
  have supply (t:ℕ) (l:lo≤t) (r:t≤hi) : Oct86.area s.U U*raw s A t =
      Oct86.area s.U U*raw s A lo+(t-lo)*(Oct86.area s.U U*slope s) := by
    rw [raw_affine l (r.trans lastHeight) full];ring
  rw [charge] at first
  rw [charge,supply hi (left.trans right) le_rfl] at last
  have core:=affine_pos left right first last
  change Oct86.rectDebit s.U h nodes moment U+Oct86.area s.U U*(2*h)*sum<Oct86.area s.U U*raw s A h
  rwa [charge,supply h left right]

def excluded (A h e a n:ℕ) (s:Shape) (U:Fin 2→ℕ) (nodes moment:ℕ) : Prop :=
  ∃ lo hi bound:ℕ, 1≤a ∧ lo≤h ∧ h≤hi ∧ hi<D ∧ s.J<D-hi ∧
    s.B*(D-lo)≤s.m*A ∧ 2*D*maxOrder s e<s.m*A ∧
    Nat.ble (totalF s.m s.B s.J A e a n hi) bound = true ∧
    Oct86.rectDebit s.U lo nodes moment U+Oct86.area s.U U*(2*lo)*bound <
      Oct86.area s.U U*volume (s.m*A) s.B s.J (D-lo) ∧
    Oct86.rectDebit s.U hi nodes moment U+Oct86.area s.U U*(2*hi)*bound <
      Oct86.area s.U U*volume (s.m*A) s.B s.J (D-hi)

theorem not_excluded {h A e:ℕ} (hp:0<h) (hl:h≤131070) (hc:h<K1.p) {Dt:PoleData h}
    (Crt:CRTLift Dt) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (top:0<s.m*A) (small:s.m*A<K1.p)
    (hbox:∀ i, U i ≤ s.U) (bs:s.B<K1.p) (width:s.B*(131071-h)≤s.m*A)
    {nodes moment:ℕ} (nodeCap:P1_7_1.nodeRows s≤nodes) (poleCap:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    {parents:Finset Surface} (nonempty:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    {f:K1_14.Equation} (prod:ProjectedProduct parents f) (ep:0<e) (deg:e≤f.natDegree)
    (ys:Finset SeedClosure) (v:SeedClosure→SeedClosure) {G:Pade.Row SeedClosure} (gp:G.primitive)
    (sheets:∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y=0) :
    ¬excluded A h e G.graphDegree ys.card s U nodes moment := by
  classical
  rintro ⟨lo,hi,bound,ap,left,right,hiD,narrow,wide,full,checked,first,last⟩
  obtain ⟨T,w,sz,pts⟩ := independent nonempty geo prod deg
  let N:=s.m*A
  have recover:N-1+1=N:=by dsimp [N];omega
  have shapeWidth:K1_14_1.rawWidthCond h s (N-1) := by
    intro q hq j _
    rw [recover]
    exact (Nat.mul_le_mul_right _ hq).trans (width.trans (by dsimp [N];omega))
  have floor:=Oct86.rectRankFloor hp hl hc Crt word s (N-1) U hbox bs shapeWidth nodeCap poleCap
  rw [recover] at floor

  let F:=fun W=>finrank FX (rectEvaluated Crt word s W U)
  let bill:=price s A e G.graphDegree ys.card hi
  have live (W:ℕ) (win:W<s.m*A) (ok:rectPower A h s W≤maxOrder s e) :
      F W ≤ Oct86.area s.U U*bill (rectPower A h s W) := by
    have est:=slice_bound hp hl Crt word U fits small geo pass T w pts ys v gp sheets
      ap hi W right hiD win ((Nat.mul_le_mul_left _ ok).trans_lt full)
    rw [sz] at est
    exact est
  have far (W:ℕ) (inside:W<s.m*A) (past:maxOrder s e<rectPower A h s W) : F W=0 := by
    have bounded : finrank FX (rectEvaluated Crt word s W U) ≤ KoalaRect.rectCapacity A h s e U (fun _=>0) W := by
      apply KoalaRect.rectCutoff_finrank_le _ _ _ _ _ _ _ _ prod.primitive.ne_zero deg (by omega) ep
      · intro P hP;exact K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U hP)
      · intro P hP;exact KoalaRect.rectEvaluated_axis Crt word hP
      · intro P hP hn;exact P0_10_1.leading_bound hp hl Crt word s W P (KoalaRect.rectEvaluated_le Crt word s W U hP) hn
      · intro P hP hn
        exact KoalaRect.rectDivides hp Crt word A s U small geo (fun q hq=>pass q hq s fits) prod inside hP hn
      · intro z
        simpa [KoalaRect.rectSlots,KoalaRect.area] using
          KoalaRect.rectSlots_antitone U (KoalaRect.axisDegree f) (Nat.zero_le z)
    rw [SpreadWindow.rect_zero A h e W s U (by omega) ep past] at bounded
    exact Nat.eq_zero_of_le_zero bounded
  have estimate:=SpreadBucket.sum_by_order hp F bill live far
  have alt:=Nat.ble_eq.mp checked
  rw [total_eq] at alt
  have cap:∑ W∈range (s.m*A), F W ≤ Oct86.area s.U U*(2*h)*bound :=
    estimate.trans (Nat.mul_le_mul_left _ alt)

  have rlo : volume (s.m*A) s.B s.J (D-lo) = raw s A lo := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ (narrow.trans_le (Nat.sub_le_sub_left (left.trans right) _))]
    simp only [raw,Nat.mul_comm (D-lo)]
  have rhi : volume (s.m*A) s.B s.J (D-hi) = raw s A hi := by
    rw [HelperWindowPrefix.volume_eq_shapeSum s _ _ narrow]
    simp only [raw,Nat.mul_comm (D-hi)]
  rw [rlo] at first
  rw [rhi] at last
  have contra := endcheck left right hiD.le wide first last
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cap _)) contra

/-- Graph classification using only the first e sheets. In particular the full
case for e = 55 needs degree 28 even when the projected degree is larger. -/
theorem counted_packet {h A e c amax:ℕ} (hp:0<h) (hl:h≤131070) (hc:h<K1.p) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (top:0<s.m*A) (small:s.m*A<K1.p)
    (hbox:∀ i, U i ≤ s.U) (bs:s.B<K1.p) (width:s.B*(131071-h)≤s.m*A)
    {nodes moment:ℕ} (nodeCap:P1_7_1.nodeRows s≤nodes) (poleCap:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    (parents:Finset Surface) (nonempty:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q) (large:2≤e) (gap:2*c<e)
    (partialPrice:∀ a,amax<a → a≤c → excluded A h e a (e-c+a) s U nodes moment)
    (full:∀ a,e+1-(e+1)/2≤a → a≤e-c → excluded A h e a e s U nodes moment) :
    ∃ f:K1_14.Equation, ProjectedProduct parents f ∧
      (f.natDegree<e ∨ ∃ G:Pade.Row K1_14_3.SeedField,G.primitive ∧
        G.graphDegree≤amax ∧ Pade.Controls (G.map (algebraMap _ Pade.Native.Sep))
          (Pade.Native.sheets parents) c) := by
  classical
  obtain ⟨f,pf,alts⟩:=Pade.Native.packet_cases parents nonempty geo e c amax large gap
  refine ⟨f,pf,?_⟩
  by_cases low:f.natDegree<e
  · exact Or.inl low
  rcases alts with tooSmall|spread|graph
  · exact False.elim (low tooSmall)
  · obtain ⟨G,S,v,gp,onSheet,kind⟩:=spread
    have take : ∃ n,n≤S.card ∧ excluded A h e G.graphDegree n s U nodes moment := by
      rcases kind with ⟨lo,hi,count⟩|⟨lo,hi,count⟩
      · exact ⟨_,count,partialPrice _ lo hi⟩
      · exact ⟨_,count,full _ lo hi⟩
    obtain ⟨n,le,price⟩:=take
    obtain ⟨T,sub,size⟩:=exists_subset_card_eq le
    let emb:Pade.Native.Sep→+*SeedClosure:=(separableClosure K1_14_3.SeedField SeedClosure).val.toRingHom
    let pts:=T.image emb
    let slope (z:SeedClosure):=if H:∃ y∈T,emb y=z then emb (v H.choose) else 0
    have atPoint (y) (hy:y∈T) : slope (emb y)=emb (v y) := by
      have H:∃ z∈T,emb z=emb y:=⟨y,hy,rfl⟩
      simp only [slope,dite_eq_left H,emb.injective H.choose_spec.2]
    have kept:pts.card=n:=(card_image_of_injective _ emb.injective).trans size
    have prohibited:=not_excluded hp hl hc Crt word U fits top small hbox bs width nodeCap poleCap
      nonempty geo pass pf (by omega : 0<e) (by omega : e≤f.natDegree) pts slope ((G.primitive_map emb).mpr gp) (by
        intro y hy
        obtain ⟨z,hz,rfl⟩:=mem_image.mp hy
        rw [atPoint z hz]
        obtain ⟨sheet,hit⟩:=onSheet z (sub hz)
        refine ⟨(Pade.Native.sheets_iff ..).mp sheet,?_⟩
        change (G.a.map emb).eval (emb z)*slope (emb z)-(G.b.map emb).eval (emb z)=0
        rw [atPoint z hz]
        simpa only [Pade.Row.err,map_sub,map_mul,eval_map_apply,map_zero] using congrArg emb hit)
    exact False.elim (prohibited (by rwa [Pade.Row.degree_map,kept]))
  · exact Or.inr graph

#print axioms slice_bound
#print axioms counted_packet
end
end Research6966.OctSlice93

/- Numeric specialization of the two-family octagon for the 179506 window.
Adapted from Coarse52_6990. Codex GPT-6, math lane. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Research6966.OctSlice93
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open HelperWindowPrefix (volume)
open scoped Classical

def bank : Shape := ⟨2953,4104,900,460000⟩
def sides : Fin 2 → ℕ := fun _ => 325269
def nodes : ℕ := 780113223614464
def pole : ℕ := 7866172868362
def bound55 : ℕ := 944500000

private theorem node_cap : P1_7_1.nodeRows bank ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows bank (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (bank.m - 2 * bank.J) bank.J = 6 * nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_cap : P1_7_1.groupedPoleMoment bank.B bank.J ≤ pole :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)

private theorem first_pos : Oct86.rectDebit bank.U 2412 nodes pole sides +
    Oct86.area bank.U sides * (2*2412) * bound55 <
    Oct86.area bank.U sides * volume (bank.m*179506) bank.B bank.J (131071-2412) := by decide +kernel

private theorem last_pos : Oct86.rectDebit bank.U 2465 nodes pole sides +
    Oct86.area bank.U sides * (2*2465) * bound55 <
    Oct86.area bank.U sides * volume (bank.m*179506) bank.B bank.J (131071-2465) := by decide +kernel

private theorem more_first : Oct86.rectDebit bank.U 2466 nodes pole sides +
    Oct86.area bank.U sides * (2*2466) * 1000000000 <
    Oct86.area bank.U sides * volume (bank.m*179506) bank.B bank.J (131071-2466) := by decide +kernel

private theorem more_last : Oct86.rectDebit bank.U 2669 nodes pole sides +
    Oct86.area bank.U sides * (2*2669) * 1000000000 <
    Oct86.area bank.U sides * volume (bank.m*179506) bank.B bank.J (131071-2669) := by decide +kernel

private theorem exclude_of_cost {h a n:ℕ} (lo:2412≤h) (hi:h≤2669) (ap:1≤a)
    (cost:Nat.ble (totalF bank.m bank.B bank.J 179506 55 a n 2465) bound55 = true ∧
      Nat.ble (totalF bank.m bank.B bank.J 179506 55 a n 2669) 1000000000 = true) :
    excluded 179506 h 55 a n bank sides nodes pole := by
  by_cases low : h ≤ 2465
  · exact ⟨2412,2465,bound55,ap,lo,low,by decide,by decide,by decide,by decide,cost.1,first_pos,last_pos⟩
  · exact ⟨2466,2669,1000000000,ap,by omega,hi,by decide,by decide,by decide,by decide,cost.2,more_first,more_last⟩

private theorem case10 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 10 38 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case11 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 11 39 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case12 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 12 40 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case13 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 13 41 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case14 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 14 42 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case15 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 15 43 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case16 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 16 44 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case17 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 17 45 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case18 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 18 46 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case19 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 19 47 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case20 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 20 48 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case21 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 21 49 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case22 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 22 50 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case23 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 23 51 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case24 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 24 52 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case25 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 25 53 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case26 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 26 54 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case27 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 27 55 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

private theorem case28 {h:ℕ} (lo:2412≤h) (hi:h≤2669) :
    excluded 179506 h 55 28 55 bank sides nodes pole :=
  exclude_of_cost lo hi (by decide) (by decide +kernel)

/-- One cell for the entire middle, including projected degree above 55. -/
theorem classify55 {h:ℕ} (lower:2412≤h) (upper:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) (S:Finset Surface) (live:S.Nonempty)
    (geo:∀ q∈S,Parent q) {envelope:Shape} (fits:TerminalBanks.inside bank envelope)
    (pass:∀ q∈S,TerminalBanks.Pass Crt word 179506 envelope q)
    {f:Equation} (whole:ProjectedProduct S f) (deg:55≤f.natDegree) :
    ∃ G:Pade.Row SeedField,G.primitive ∧ G.graphDegree≤9 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 27 := by
  have left (a:ℕ) (lo:9<a) (hi:a≤27) :
      excluded 179506 h 55 a (55-27+a) bank sides nodes pole := by
    interval_cases a
    · exact case10 lower upper
    · exact case11 lower upper
    · exact case12 lower upper
    · exact case13 lower upper
    · exact case14 lower upper
    · exact case15 lower upper
    · exact case16 lower upper
    · exact case17 lower upper
    · exact case18 lower upper
    · exact case19 lower upper
    · exact case20 lower upper
    · exact case21 lower upper
    · exact case22 lower upper
    · exact case23 lower upper
    · exact case24 lower upper
    · exact case25 lower upper
    · exact case26 lower upper
    · exact case27 lower upper
  have right (a:ℕ) (lo:28≤a) (hi:a≤28) :
      excluded 179506 h 55 a 55 bank sides nodes pole := by
    obtain rfl : a=28 := by omega
    exact case28 lower upper
  have width : bank.B * (131071-h) ≤ bank.m * 179506 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    counted_packet (A:=179506) (e:=55) (c:=27) (amax:=9)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word sides fits (by decide) (by decide)
      (fun _ => by change 325269 ≤ 460000; decide) (by decide) width node_cap pole_cap S live geo pass
      (by decide) (by decide) left (fun a h1 h2 => right a (by omega) (by omega))
  · exact (Nat.not_lt_of_ge (deg.trans_eq (NearTerminal.same_degree whole proof)) small).elim
  · exact graph

#print axioms classify55
end Research6966.OctSlice93

/-!
A payment bound through degree 54. The remaining branch has a factor of
degree at least 34 and second width at least 2180. Uses the recursive
marked count of MergeFactor6990, adapted from the gunjoh001 construction
8991a39f-a753-47cb-aeb3-6ecbe7f1583e (Apache-2.0).
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Koala6993.Middle93

open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Koala6978.ShaveS2Core
open scoped Classical
noncomputable section

def net (credit e : ℕ) := coeffP e * p - credit

theorem base_pay (credit : ℕ) {x y z : ℕ} (le : y ≤ x) (hi : z ≤ 63) :
    priceS2 z x y ≤ (credit + coeffP 63)*x + net credit z*y + 2*z^2 := by
  unfold priceS2 priceS2Axis
  split
  · exact Nat.zero_le _
  have c := Nat.mul_le_mul_right x (coeffP_mono hi)
  have e : coeffP z * p ≤ credit + net credit z := by unfold net; omega
  have t := Nat.mul_le_mul_right y e
  rw [add_mul] at t
  have v := Nat.mul_le_mul_left credit le
  have u : (max 3 z - 1)*z ≤ 2*z^2 := by
    have h : max 3 z - 1 ≤ 2*z := by omega
    exact (Nat.mul_le_mul_right z h).trans (by rw [pow_two,mul_assoc])
  rw [mul_add,← mul_assoc,add_mul]
  omega

def grossH (i : ℕ) := p * max (coeffP i) (64*i)
def regularL (i : ℕ) := 4559 * grossH i

theorem regular_add (a b : ℕ) (le : a+b ≤ 63) : regularL a + regularL b ≤ regularL (a+b) := by
  have t : ∀ i j : Fin 64, i.val+j.val ≤ 63 →
      regularL i.val + regularL j.val ≤ regularL (i.val+j.val) := by decide +kernel
  exact t ⟨a,by omega⟩ ⟨b,by omega⟩ le

def price54_93 (i : ℕ) : ℕ :=
  max (4193 * (grossH (min i 33) + grossH (i-33))) (net 0 i * 2179)

theorem add54_93 (a b : ℕ) (le : a+b ≤ 54) :
    price54_93 a + price54_93 b ≤ price54_93 (a+b) := by
  have t : ∀ i j : Fin 55, i.val+j.val ≤ 54 →
      price54_93 i.val + price54_93 j.val ≤ price54_93 (i.val+j.val) := by decide +kernel
  exact t ⟨a,by omega⟩ ⟨b,by omega⟩ le

theorem cover54_93 (i x : ℕ) (le : x ≤ 4193) (alt : i ≤ 33 ∨ x < 2180) :
    net 0 i * x ≤ price54_93 i := by
  rcases alt with sm | sm
  · have h : net 0 i ≤ grossH i := by
      unfold net grossH
      rw [Nat.sub_zero,mul_comm (coeffP i)]
      exact Nat.mul_le_mul_left _ (le_max_left ..)
    apply le_trans _ (le_max_left ..)
    rw [min_eq_left sm, mul_comm (net 0 i)]
    exact Nat.mul_le_mul le (h.trans (Nat.le_add_right ..))
  · exact (Nat.mul_le_mul_left _ (show x ≤ 2179 by omega)).trans (le_max_right ..)

end
end Koala6993.Middle93

/- Recalculate the marked-point tariff at the actual 179506 agreement.
The height ceiling of the model is arbitrary. Adapted from Link80Marked,
Koala6993.Middle93 and MergeFactor6990 of the private 69.91 tree. Sources
include gunjoh001 (8991a39f, Apache-2.0) and the retained proofs credited
below. Codex GPT-6 math lane. -/

-- Source: Research6969.NearFactorPrice
section Z6969Source0429
set_option autoImplicit true
-- Adapted from the promoted lower-track proof at 2a99570fe043b6dabeac1e52f807826c8859d717.
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace Research6969.Link93FactorPrice
open Polynomial Finset
open K1 (K I p)
open K1_14 (L liftPoly)
open Lower6960
open RetainedShortening (Word)
open RetainedCompression (Curve ordinate parameter view view_y view_z
  MarkedFiber no_zero_degree constant_price specialize height evaluate_view evaluate
  aggregate box_iff abscissa_le_height pure_node_price_6969)
open Lower6960.Near6969Compression (escape heightCap proper_cut_price)
open RetainedLinear (GeometricallyLinear)
open CurvatureSquares (Ordinate zView xView ordEval)
open scoped Polynomial
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

abbrev agreement : ℕ := 179506
abbrev wordDegree : ℕ := 133740
abbrev rate := MarkedEvaluation.rate

private theorem node_coefficient_6971 (P : Ordinate) (i : I) (j : ℕ) :
    ((RetainedCompression.atNode P i).coeff j).natDegree≤(zView P).natDegree := by
  rw [RetainedCompression.atNode,coeff_map,coe_evalRingHom]
  exact (CurvatureSquares.node_height ..).trans (CurvatureSquares.coeff_caps P j).2

private theorem root_at_node_6971 {P : Ordinate} {z : L} {S : (Polynomial K)}
    (mark : MarkedFiber P z (liftPoly S)) (i : I) :
    ((RetainedCompression.atNode P i).map (evalRingHom z)).eval (algebraMap K L (S.eval (K1.node i)))=0 := by
  let x := algebraMap K L (K1.node i)
  have commute : (specialize P z).map (evalRingHom x)=(RetainedCompression.atNode P i).map (evalRingHom z) := by
    apply Polynomial.ext
    intro n
    simp only [specialize,RetainedCompression.atNode,x,coeff_map,coe_mapRingHom,coe_evalRingHom]
    exact (CurvatureSquares.node_eval (P.coeff n) (algebraMap K L (K1.node i)) z).symm
  have value : (liftPoly S).eval x=algebraMap K L (S.eval (K1.node i)) := by
    rw [liftPoly,show x=algebraMap K L (K1.node i) from rfl,Polynomial.eval_map_apply]
  have h := congrArg (Polynomial.eval x) mark.root
  have eq := Polynomial.eval_map_apply (f:=evalRingHom x)
    (p:=specialize P z) (x:=liftPoly S)
  rw [commute,coe_evalRingHom,value] at eq
  exact eq.trans (h.trans eval_zero)

private theorem pure_node_price_6971 {w s T} (W : Word 179506 133740 w s T)
    (z : K → L) (inj : Set.InjOn z (T:Set K)) (P : Ordinate) (irr : Irreducible P)
    (pos : 0<P.natDegree) (pure : RetainedCompression.PureNodes w P)
    (marks : ∀ γ∈T, MarkedFiber P (z γ) (liftPoly (s γ))) :
    T.card≤18*(zView P).natDegree+1 := by
  classical
  apply CurvatureVotes.minority_count W (by decide) (Or.inl (by decide +kernel))
  intro i
  let Q := RetainedCompression.atNode P i
  let a := Q.leadingCoeff
  let g := Q.eval (C (algebraMap K L (w i)))
  have cn (j : ℕ) : (Q.coeff j).natDegree≤(zView P).natDegree := node_coefficient_6971 P i j
  have fits : g.natDegree≤(zView P).natDegree := by
    dsimp only [g]
    rw [eval_eq_sum,Polynomial.sum_def]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    rw [← C_pow]
    exact (natDegree_mul_C_le ..).trans (cn j)
  by_cases nonzero : g≠0
  · left
    apply (CurvatureSquares.root_count (inj.mono (filter_subset _ _)) g nonzero _).trans fits
    intro γ hγ
    obtain ⟨active,hit⟩ := mem_filter.mp hγ
    have hz := root_at_node_6971 (marks γ active) i
    have eq := Polynomial.eval_map_apply (f:=evalRingHom (z γ))
      (p:=Q) (x:=C (algebraMap K L (w i)))
    rw [coe_evalRingHom,eval_C] at eq
    rw [hit] at hz
    exact eq.symm.trans hz
  · right
    have qn : Q≠0 := CurvatureSquares.node_ne P irr pos _
    have an : a≠0 := leadingCoeff_ne_zero.mpr qn
    apply (CurvatureSquares.root_count (inj.mono (filter_subset _ _)) a an _).trans
      (by simpa only [a,coeff_natDegree] using cn Q.natDegree)
    intro γ hγ
    obtain ⟨active,miss⟩ := mem_filter.mp hγ
    have hz := root_at_node_6971 (marks γ active) i
    have packed := pure i (not_ne_iff.mp nonzero)
    change Q=C a*(Polynomial.X-C (C (algebraMap K L (w i))))^P.natDegree at packed
    change (Q.map (evalRingHom (z γ))).eval (algebraMap K L ((s γ).eval (K1.node i)))=0 at hz
    rw [packed,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
      eval_C,coe_evalRingHom,eval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr ((algebraMap K L).injective.ne miss)))

theorem rate_mono : Monotone rate := by
  intro e n le
  unfold rate MarkedEvaluation.rate
  exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 9 le) _) (Nat.sub_le_sub_right le 1))
    (Nat.mul_le_mul_left 2 le)) 1

private theorem vote_scale : CurvatureVotes.VoteScale agreement wordDegree 18 :=
  Or.inl (by decide +kernel)

private theorem word_roots {U : Finset K} (s : K → K[X]) (label : K → L) (Q : Ordinate)
    (H : ∀ γ∈U, MarkedFiber Q (label γ) (liftPoly (s γ))) :
    ∀ γ∈U, ordEval (label γ) ((s γ).map (algebraMap K L)) Q=0 := by
  intro γ hγ
  change Q.eval₂ (mapRingHom (evalRingHom (label γ))) (liftPoly (s γ))=0
  rw [← eval_map]
  exact (H γ hγ).root

theorem factor {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    {Q : Ordinate} (ir : Irreducible Q) (n : ℕ) (lo : 3≤n) (hi : n<64)
    (degree : Q.natDegree≤n) (mark : ∀ γ∈T, MarkedFiber Q (label γ) (liftPoly (s γ))) :
    T.card≤rate n*(zView Q).natDegree+(n-1)*Q.natDegree := by
  classical
  rcases T.eq_empty_or_nonempty with empty | ⟨γ,hγ⟩
  · simp [empty]
  let q := view.symm Q
  let e := Q.natDegree
  let v := (zView Q).natDegree
  have qp : Irreducible q := (MulEquiv.irreducible_iff view.symm).mpr ir
  have y : q.degreeOf ordinate=e := by rw [← view_y, RingEquiv.apply_symm_apply]
  have z : q.degreeOf parameter=v := by rw [← view_z, RingEquiv.apply_symm_apply]
  have pos : 0<e := no_zero_degree (mark γ hγ)
  have tRate : 24≤rate n := (by decide : 24≤rate 3).trans (rate_mono lo)
  have vRate : 18≤rate n := (by decide : 18≤24).trans tRate
  have budget : e≤(n-1)*e := Nat.le_mul_of_pos_left _ (by omega)
  have inj : Set.InjOn label (T : Set K) := inject.injOn
  by_cases hv : v=0
  · have Sinj : Set.InjOn (fun x=>liftPoly (s x)) (T:Set K) :=
      (Polynomial.map_injective _ (algebraMap K L).injective).comp_injOn words.distinct
    exact (constant_price Q T label (fun x=>liftPoly (s x)) Sinj hv mark).trans
      (budget.trans (Nat.le_add_left ..))
  have roots := word_roots s label Q mark
  by_cases linear : e=1
  · have count := CurvatureSquares.irreducible_linear_node words (algebraMap K L) label inj
      (by decide) vote_scale Q ir linear roots
    exact count.trans (Nat.add_le_add (Nat.mul_le_mul_right _ vRate) (pos.trans_le budget))
  have el : 2≤e := by omega
  by_cases tall : heightCap e wordDegree < height wordDegree q
  · let param (j : T) := label j.val
    let root (j : T) := liftPoly (s j.val)
    have deg (j : T) : (root j).natDegree≤wordDegree := by
      simpa only [root,liftPoly,natDegree_map_eq_of_injective (algebraMap K L).injective]
        using words.degree j.val j.property
    have rootsF (j : T) : evaluate (param j) (root j) q=0 := by
      rw [evaluate_view,RingEquiv.apply_symm_apply]
      exact (mark j.val j.property).root
    obtain ⟨G,_,nondiv,box,_,rootsG⟩ :=
      escape param root wordDegree (by decide) deg q qp.ne_zero el y z rootsF tall
    have ⟨gy,gz⟩ := (box_iff _ _ _).mp box
    have price := proper_cut_price T label (fun j=>liftPoly (s j))
      inj q G qp nondiv pos y z gy gz (fun j hj=>rootsF ⟨j,hj⟩)
      (fun j hj=>rootsG ⟨j,hj⟩)
    have ceiling : 14*e≤rate n := by
      by_cases two : e=2
      · simpa only [two] using ((by decide : 28≤rate 3).trans (rate_mono lo))
      have three : 3≤e := by omega
      have ratio : 14*e≤rate e :=
        (by decide +kernel : ∀ i : Fin 64, 3 ≤ i.val → 14*i.val ≤ rate i.val)
          ⟨_,degree.trans_lt hi⟩ three
      exact ratio.trans (rate_mono degree)
    exact (price.trans (Nat.mul_le_mul_right _ ceiling)).trans (Nat.le_add_right ..)
  · have wt := Nat.le_of_not_gt tall
    by_cases two : e=2
    · have D : 2*(xView Q).natDegree<p := by
        have a := abscissa_le_height q wordDegree
        rw [RingEquiv.apply_symm_apply] at a
        exact (Nat.mul_le_mul_left 2 (a.trans wt)).trans_lt (by rw [two]; decide)
      have count := CurvatureSquares.degree_two_count words (algebraMap K L) label inj
        (by decide) vote_scale Q ir two D roots
      have add : 2≤(n-1)*e := el.trans budget
      exact count.trans (Nat.add_le_add
        (Nat.mul_le_mul_right _ (show max 8 18≤rate n from vRate)) add)
    have three : 3≤q.degreeOf ordinate := by rw [y]; omega
    have mark' (j : K) (hj : j ∈ T) : MarkedFiber (view q) (label j) (liftPoly (s j)) := by
      simpa only [q,RingEquiv.apply_symm_apply] using mark j hj
    have charge : T.card≤rate (q.degreeOf ordinate)*(q.degreeOf parameter)+
        (q.degreeOf ordinate-1)*q.degreeOf ordinate := by
      by_cases pure : GeometricallyLinear (view q)
      · have irr : Irreducible (view q) := (MulEquiv.irreducible_iff view).mpr qp
        have pos' : 0<(view q).natDegree := by rw [view_y];omega
        have nodes := RetainedLinear.pure_of_geometrically_linear w (view q) irr pos' pure
        have bound := pure_node_price_6971 (w:=w) (s:=s) (T:=T)
          words label inj (view q) irr pos' nodes mark'
        rw [view_z] at bound
        exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ((by decide : 18≤rate 3).trans (rate_mono three)))
          (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))))
      · exact MarkedEvaluation.nonlinear_near6969 wordDegree T label inject (fun j=>liftPoly (s j)) q qp three
          (Or.inr ⟨y.symm ▸ degree.trans_lt hi, by decide⟩) (Nat.pos_of_ne_zero (z.symm ▸ hv)) (y.symm ▸ wt) pure mark'
    rw [y,z] at charge
    exact charge.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (rate_mono degree))
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right degree 1)))

/-- The factored tariff for any integral retained ordinate, with no
dependency on how the marks or the integral equation were produced. -/
theorem price {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : Word agreement wordDegree w s T) (label : K → L) (inject : Function.Injective label)
    (P : Ordinate) (pn : P≠0) (n B : ℕ) (lo : 3≤n) (hi : n<64)
    (degree : P.natDegree≤n) (bound : (zView P).natDegree≤B)
    (marks : ∀ γ∈T, MarkedFiber P (label γ) (liftPoly (s γ))) :
    T.card≤rate n*B+(n-1)*P.natDegree := by
  have chosen := aggregate P T label (fun j=>liftPoly (s j)) (rate n) (n-1) pn marks (by
    intro Q ir dvd U sub mark
    have W : Word agreement wordDegree w s U :=
      ⟨words.distinct.mono sub,fun j hj=>words.degree j (sub hj),fun j hj=>words.hits j (sub hj)⟩
    exact factor W label inject ir n lo hi ((natDegree_le_of_dvd dvd pn).trans degree) mark)
  exact chosen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

end Research6969.Link93FactorPrice
end Z6969Source0429

-- Source: Research6969.NearMarked64
section Z6969Source0437
set_option autoImplicit true
-- Adapted from the promoted lower-track proof at 2a99570fe043b6dabeac1e52f807826c8859d717.
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace Research6969.NearMarked93
open Polynomial Finset
open K1 (K)
open K1_14 (FX Seeds Equation graphEval atX)
open K1_14_2 (SeedField)
open KoalaRect (axisDegree)
open Research6966.NativeMarkedTariff (width)
noncomputable section

/-- A retained root of degree at most 63 can use the same field-theoretic
price at every transition height, including roots reassigned across packets. -/
theorem count64_93 {mx:ℕ} {u deleted} {M:P1.ModelAt mx u deleted} {Γ T:Finset K}
    (F:P1.FamilyAt 179506 M Γ) (sub:T⊆Γ) (hi:M.overhead.toNat≤2669)
    {f:Equation} (positive:0<f.natDegree) (separable:(f.map (algebraMap Seeds SeedField)).Separable)
    (n v x y:ℕ) (large:3≤n) (legal:n<64) (deg:f.natDegree≤n)
    (total:∀ i,(f.coeff i).totalDegree≤v) (xc:axisDegree f 0≤x) (yc:axisDegree f 1≤y)
    (small:(2*f.natDegree-1)*axisDegree f 0<K1.p)
    (roots:∀γ∈T,(f.map (graphEval (M.label γ))).eval (atX (F.scalar γ))=0) :
    T.card≤(Research6969.Link93FactorPrice.rate n+2*f.natDegree-1)*width v x y+(n-1)*f.natDegree := by
  classical
  have inject:Function.Injective M.label:=fun _ _ h=>sub_left_inj.mp h
  obtain ⟨S,P,inside,pn,pe,wide,marks,split⟩:=Research6966.NativeMarkedTariff.split M.label F.scalar
    inject.injOn positive separable (Research6966.NativeMarkedTariff.coeff_cap total xc yc) small roots
  have domain:S⊆Γ:=inside.trans sub
  have words:RetainedShortening.Word 179506 133740 M.word F.scalar S:=by
    refine ⟨F.distinct.mono domain,?_,?_⟩
    · intro γ hγ
      rcases (F.mark γ (domain hγ)).scalar_degree with zero|bd
      · simp [zero]
      · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at bd
        omega
    · intro γ hγ
      let m:=F.mark γ (domain hγ)
      exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩
  have pay:=Research6969.Link93FactorPrice.price words (fun γ=>algebraMap K K1_14.L (M.label γ))
    ((algebraMap K K1_14.L).injective.comp inject) P pn n _ large legal (pe.le.trans deg) wide marks
  rw [pe] at pay
  apply split.trans
  calc _ ≤ (2*f.natDegree-1)*width v x y+
        (Research6969.Link93FactorPrice.rate n*width v x y+(n-1)*f.natDegree) := Nat.add_le_add_left pay _
    _ = _ := by
      rw [show Research6969.Link93FactorPrice.rate n+2*f.natDegree-1=
        Research6969.Link93FactorPrice.rate n+(2*f.natDegree-1) by omega,Nat.add_mul]
      omega

end
end Research6969.NearMarked93
end Z6969Source0437

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Koala6993.Middle93
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_4 (seedDegree seedDegree_mul)
open KoalaRect (axisDegree)
open Research6969
open Koala6978.ShaveS2Core
open scoped Classical
noncomputable section
variable {mx:ℕ} {u : P1.Words} {del : Finset I} {M : P1.ModelAt mx u del}
  {Γ : Finset K} {F : P1.FamilyAt 179506 M Γ}

theorem marked_count93 {T : Finset K} (sub : T ⊆ Γ) (hi : M.overhead.toNat ≤ 2669)
    (P : Equation) (prim : P.IsPrimitive) (sep : (P.map (algebraMap Seeds SeedField)).Separable)
    (small : P.natDegree < 64) (char : (2*P.natDegree-1)*K1_14_4.seedDegree P < p)
    (roots : ∀ z ∈ T, (P.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0) :
    T.card ≤ priceS2 P.natDegree (K1_14_4.seedDegree P) (KoalaRect.axisDegree P 1) := by
  by_cases zero : P.natDegree = 0
  · have unit := Research6969.JointOwnership.zero_grade_unit prim zero
    have empty : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact ((unit.map (Polynomial.mapRingHom (graphEval (M.label z)))).map
        (Polynomial.evalRingHom (atX (F.scalar z)))).ne_zero (roots z hz)
    simp [empty]
  · let v := K1_14_4.seedDegree P
    let y := KoalaRect.axisDegree P 1
    have x := axisDegree_le_seedDegree P 0
    have cnt := Research6969.NearMarked93.count64_93 F sub hi
      (Nat.pos_of_ne_zero zero) sep (max 3 P.natDegree) v v y (le_max_left ..)
      (max_lt (by decide) small) (le_max_right ..) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl)
      x le_rfl ((Nat.mul_le_mul_left _ x).trans_lt char) roots
    rw [priceS2,priceS2Axis,if_neg zero,coeffP_pos_eq zero]
    exact cnt.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_right _ _)) _)

theorem recursive_pay93 (credit : ℕ) (L : ℕ → ℕ) (n : ℕ) (hn : n ≤ 63)
    (sup : ∀ a b, a+b ≤ n → L a + L b ≤ L (a+b))
    (hi : M.overhead.toNat ≤ 2669) (k : ℕ) {J : Equation} {T : Finset K}
    (sub : T ⊆ Γ) (prim : J.IsPrimitive)
    (sep : (J.map (algebraMap Seeds SeedField)).Separable)
    (dg : J.natDegree ≤ n) (fuel : J.natDegree ≤ k) (sc : seedDegree J ≤ 60000)
    (bound : ∀ H : Equation, H ∣ J → Irreducible H → net credit H.natDegree * axisDegree H 1 ≤ L H.natDegree)
    (roots : ∀ z ∈ T, (J.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0) :
    T.card ≤ (credit + coeffP 63)*seedDegree J + L J.natDegree + 2*J.natDegree^2 := by
  induction k generalizing J T with
  | zero =>
    have h : J.natDegree = 0 := by omega
    have q := marked_count93 (F:=F) sub hi J prim sep (by omega) (by rw [h]; simp [K1.p]) roots
    rw [h,priceS2,priceS2Axis,if_pos rfl] at q
    exact q.trans (Nat.zero_le _)
  | succ k ih =>
    by_cases simple : J.natDegree = 0 ∨ Irreducible J
    · have ch := (Nat.mul_le_mul (show 2*J.natDegree-1 ≤ 125 by omega) sc).trans_lt
        (show 125*60000 < p by decide)
      have ct := marked_count93 (F:=F) sub hi J prim sep (by omega) ch roots
      have b : net credit J.natDegree * axisDegree J 1 ≤ L J.natDegree := by
        rcases simple with eq|ir
        · simp [eq,net,coeffP_zero]
        exact bound J dvd_rfl ir
      exact (ct.trans (base_pay credit (axisDegree_le_seedDegree J 1) (dg.trans hn))).trans
        (Nat.add_le_add_right (Nat.add_le_add_left b _) _)
    push Not at simple
    have nu : ¬ IsUnit J := fun v => simple.1 (natDegree_eq_zero_of_isUnit v)
    obtain ⟨A,B,eq,na,nb⟩ : ∃ A B : Equation, J=A*B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
      by_contra! h
      exact simple.2 ⟨nu, fun a b he => or_iff_not_imp_left.mpr (h a b he)⟩
    have ad : A ∣ J := ⟨B,eq⟩
    have bd : B ∣ J := ⟨A,eq.trans (mul_comm ..)⟩
    have ap := isPrimitive_of_dvd prim ad
    have bp := isPrimitive_of_dvd prim bd
    have an : A.natDegree ≠ 0 := fun h => na (JointOwnership.zero_grade_unit ap h)
    have bn : B.natDegree ≠ 0 := fun h => nb (JointOwnership.zero_grade_unit bp h)
    have d : J.natDegree = A.natDegree+B.natDegree := by rw [eq,natDegree_mul ap.ne_zero bp.ne_zero]
    have s : seedDegree J = seedDegree A+seedDegree B := by rw [eq,seedDegree_mul ap.ne_zero bp.ne_zero]
    rw [eq,Polynomial.map_mul] at sep
    let test := fun z => (A.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0
    have ca := ih (J:=A) ((filter_subset test T).trans sub) ap (sep.of_dvd (dvd_mul_right ..))
      (by omega) (by omega) (by omega) (fun H h => bound H (h.trans ad)) (fun z hz => (mem_filter.mp hz).2)
    have cb := ih (J:=B) ((filter_subset (fun z => ¬test z) T).trans sub) bp (sep.of_dvd (dvd_mul_left ..))
      (by omega) (by omega) (by omega) (fun H h => bound H (h.trans bd)) (by
        intro z hz
        have r := roots z (mem_filter.mp hz).1
        rw [eq,Polynomial.map_mul,eval_mul,mul_eq_zero] at r
        exact r.resolve_left (mem_filter.mp hz).2)
    have sq : 2*A.natDegree^2 + 2*B.natDegree^2 ≤ 2*(A.natDegree+B.natDegree)^2 := by nlinarith
    have both := T.card_filter_add_card_filter_not test
    have add := sup A.natDegree B.natDegree (by omega)
    rw [d,s,mul_add,← both]
    refine (Nat.add_le_add ca cb).trans ?_
    calc
      _ = (credit+coeffP 63)*seedDegree A + (credit+coeffP 63)*seedDegree B +
          (L A.natDegree + L B.natDegree) + (2*A.natDegree^2+2*B.natDegree^2) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left add _) sq

#print axioms recursive_pay93

theorem cash54_at179506 {parents : Finset Surface} {f : Equation} {T : Finset K}
    (pr : ProjectedProduct parents f) (hi : M.overhead.toNat ≤ 2669) (sub : T ⊆ Γ)
    (sc : seedDegree f ≤ 60000)
    (roots : ∀ z ∈ T, (f.map (graphEval (M.label z))).eval (atX (F.scalar z)) = 0)
    (dg : f.natDegree ≤ 54)
    (width : ∀ H : Equation, H ∣ f → Irreducible H → axisDegree H 1 ≤ 4193) :
    T.card + 152700000000000000 ≤ 274740684965377448 ∨
      ∃ H : Equation, H ∣ f ∧ Irreducible H ∧ 34 ≤ H.natDegree ∧ 2180 ≤ axisDegree H 1 := by
  by_cases small : ∀ H : Equation, H ∣ f → Irreducible H →
      H.natDegree ≤ 33 ∨ axisDegree H 1 < 2180
  · left
    have est := recursive_pay93 (F:=F) 0 price54_93 54 (by decide) add54_93 hi _ sub pr.primitive
      pr.separable dg le_rfl sc (fun H d i => cover54_93 _ _ (width H d i) (small H d i)) roots
    have top : ∀ i : Fin 55, (0+coeffP 63)*60000 + price54_93 i.val + 2*i.val^2 +
        152700000000000000 ≤ 274740684965377448 := by decide +kernel
    exact (Nat.add_le_add_right (est.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ sc) _) _)) _).trans (top ⟨_,Nat.lt_succ_of_le dg⟩)
  push Not at small
  obtain ⟨H,dvd,ir,large,wide⟩ := small
  exact Or.inr ⟨H,dvd,ir,large,wide⟩

#print axioms cash54_at179506
end
end Koala6993.Middle93

/- Combine the two degree cases at the 179506 agreement. The transfer from
local equations follows MergeGross6990 and the large irreducible argument
follows Narrow6990 (gunjoh001 8991a39f, Apache-2.0). Codex GPT-6 math lane. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace Koala6993.Middle93
open K1 (K I p)
open K1_14 K1_14_3 Polynomial Finset
open K1_14_1 (PoleData CRTLift)
open K1_14_4 (seedDegree)
open KoalaRect (axisDegree)
open Research6966 Research6969 Research6966.AxisWitness89
open Koala6978.ShaveS2Core
open scoped Classical
noncomputable section

def LocalWidth93 (parents : Finset Surface) : Prop :=
  ∀ q ∈ parents, ∃ T : Equation, T ≠ 0 ∧ C T ∈ q.asIdeal ∧ axisDegree T 1 ≤ 4193

theorem factor_width93 {parents : Finset Surface} (geo : ∀ q ∈ parents, Parent q)
    {f H : Equation} (pr : ProjectedProduct parents f) (localW : LocalWidth93 parents)
    (dvd : H ∣ f) (ir : Irreducible H) : axisDegree H 1 ≤ 4193 := by
  have hp := isPrimitive_of_dvd pr.primitive dvd
  have pos : H.natDegree ≠ 0 := fun h => ir.not_isUnit (JointOwnership.zero_grade_unit hp h)
  obtain ⟨B,eq⟩ := dvd
  have bp := isPrimitive_of_dvd pr.primitive (show B∣f from ⟨H,eq.trans (mul_comm ..)⟩)
  have dk := congrArg natDegree eq
  rw [natDegree_mul hp.ne_zero bp.ne_zero] at dk
  obtain ⟨q,hq,out⟩ : ∃ q ∈ parents, C B ∉ q.asIdeal := by
    by_contra! h
    have := natDegree_le_of_dvd (NativeOrdinateMass.divides_of_member pr h) bp.ne_zero
    omega
  have hit := pr.vanishes q hq
  rw [eq,map_mul] at hit
  have own := (q.isPrime.mem_or_mem hit).resolve_right out
  obtain ⟨A,ap,ai,_⟩ := irreducible_sheet89 (geo q hq)
  have ass := ai.associated_of_dvd ir (cut_ground ap own)
  obtain ⟨T,tn,mem,cap⟩ := localW q hq
  obtain ⟨R,er⟩ := ass.dvd'.trans (cut_ground ap mem)
  have rn := right_ne_zero_of_mul (er ▸ tn : H*R ≠ 0)
  rw [er,KoalaRect.axisDegree_mul hp.ne_zero rn] at cap
  omega

def regular93 (i:ℕ) := 4193 * grossH i

theorem regular93_add (a b:ℕ) (le:a+b≤63) :
    regular93 a + regular93 b ≤ regular93 (a+b) := by
  have h := regular_add a b le
  unfold regularL at h
  rw [← Nat.mul_add] at h
  unfold regular93
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left h (by decide))

theorem regular93_cost (i x:ℕ) (le:x≤4193) : net 0 i * x ≤ regular93 i := by
  have h : net 0 i ≤ grossH i := by
    unfold net grossH
    rw [Nat.sub_zero,mul_comm (coeffP i)]
    exact Nat.mul_le_mul_left _ (le_max_left ..)
  rw [mul_comm]
  exact Nat.mul_le_mul le h

def content93 (e a:ℕ) : ℕ := if e≤54 then e-34+a else 27
def grade93 (e:ℕ) : ℕ := if e≤54 then 6 else 9

theorem joint93 {mx:ℕ} {u:P1.Words} {del:Finset I} {M:P1.ModelAt mx u del}
    {Γ:Finset K} {F:P1.FamilyAt 179506 M Γ} {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (word:I→L) (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2669)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    (localW:LocalWidth93 parents)
    {f:Equation} (pr:ProjectedProduct parents f)
    (sc:seedDegree f≤60000) {T:Finset K} (sub:T⊆Γ)
    (roots:∀ z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0) :
    T.card+152700000000000000≤274740684965377448 ∨
    (40≤f.natDegree ∧ ∃ G:Pade.Row SeedField,G.primitive ∧ G.graphDegree≤grade93 f.natDegree ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
        (content93 f.natDegree G.graphDegree)) := by
  have width (H:Equation) (d:H∣f) (i:Irreducible H) : axisDegree H 1 ≤ 4193 :=
    factor_width93 geo pr localW d i
  by_cases small:f.natDegree≤39
  · have est := recursive_pay93 (F:=F) 0 regular93 63 (by decide) regular93_add hi _ sub
      pr.primitive pr.separable (by omega) le_rfl sc
      (fun H d i => regular93_cost _ _ (width H d i)) roots
    have top : ∀ i : Fin 40, (0+coeffP 63)*60000 + regular93 i.val + 2*i.val^2 +
        152700000000000000 ≤ 274740684965377448 := by decide +kernel
    exact Or.inl ((Nat.add_le_add_right (est.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ sc) _) _)) _).trans (top ⟨_,Nat.lt_succ_of_le small⟩))
  by_cases low:f.natDegree≤54
  · rcases cash54_at179506 (F:=F) pr hi sub sc roots low width with paid|⟨H,dv,ir,big,hz⟩
    · exact Or.inl paid
    have hc := width H dv ir
    obtain ⟨R,eq⟩ := dv
    obtain ⟨q,hq,pq,iq⟩ := projected_factor89 geo pr eq ir big
    have hr := right_ne_zero_of_mul (eq ▸ pr.primitive.ne_zero : H*R ≠ 0)
    have same (r : Surface) (mem : r∈parents) (y v z : SeedClosure)
        (hit : OnSeedFibre q y v) (bad : OnSeedFibre r y z) : v=z := by
      by_contra neq
      exact Research6966.AxisNarrow93.multiple lo hi Crt word (geo _ hq) (geo _ mem)
        (pass _ hq) (pass _ mem) pq iq big hz hit bad neq
    obtain ⟨G,gp,N,owner⟩ := scalar_row89 (geo _ hq) (same _ hq)
    obtain ⟨U,up,cap,zeroBound,good⟩ := Research6966.AxisNarrow93.single lo hi Crt word (geo _ hq)
      (pass _ hq) pq ir big hz (by omega) gp N owner
    have bound := control_pair89 (geo _ hq) pq iq pr eq zeroBound good same
    refine Or.inr ⟨by omega,U,up,by simpa only [grade93,ite_eq_left low] using cap,?_⟩
    rw [content93,ite_eq_left low]
    intro s v ok
    have deg := congrArg natDegree eq
    rw [natDegree_mul ir.ne_zero hr] at deg
    exact (bound s v ok).trans (by omega)
  have live : parents.Nonempty := by
    by_contra empty
    have dvd := NativeOrdinateMass.divides_of_member (D:=1) pr (fun q h => False.elim (empty ⟨q,h⟩))
    have zero := natDegree_le_of_dvd dvd (one_ne_zero : (1:Equation) ≠ 0)
    simp only [natDegree_one] at zero
    omega
  obtain ⟨G,gp,cap,ctl⟩ := Research6966.OctSlice93.classify55 lo hi Crt word parents live geo
    (envelope:=Research6966.AxisNarrow93.envelope) (by unfold TerminalBanks.inside; decide) pass pr (by omega)
  exact Or.inr ⟨by omega,G,gp,by simpa only [grade93,ite_eq_right low] using cap,
    by simpa only [content93,ite_eq_right low] using ctl⟩

#print axioms regular93_add
#print axioms joint93
end
end Koala6993.Middle93
