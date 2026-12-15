import ProximityPrize.SubmissionLower.Proof04Volume

/-!
Polarization by signed forward differences. The wall cases are included.
The factor d! is applied before the limit so prices use the same
normalization as Part23.delta.
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

namespace Koala6979.Proof04
noncomputable section
open Part23 Filter Topology

variable {s:ℕ}

abbrev Form (s:ℕ):=Caps s →+ ℝ

def axis (i:Fin s):Form s where
  toFun a:= (a i:ℝ)
  map_zero' :=by simp
  map_add' _ _:=by simp

def coord (firstForm secondForm:Form s) (r:ℕ) (a:Caps s):ℝ:=firstForm a * max (secondForm a) 0 ^ r

def sq (F:Caps s → ℝ) (t a b:Caps s):=
  F (t+a+b) + F t - (F (t+b) + F (t+a))

def cube (F:Caps s → ℝ) (t a b c:Caps s):=sq F (t+c) a b - sq F t a b

def PairLead (d:ℕ) (v a b:Caps s) (F:Caps s → ℝ) (B:ℝ):Prop:=
  Tendsto (fun l:ℕ => (d.factorial:ℝ) * sq F (l • v) a b / (l:ℝ)^d)
    atTop (𝓝 B)

def TripleLead (v a b c:Caps s) (F:Caps s → ℝ) (B:ℝ):Prop:=
  Tendsto (fun l:ℕ => (Nat.factorial 2:ℝ) * cube F (l • v) a b c / (l:ℝ)^2)
    atTop (𝓝 B)

private theorem inv_limit {P:ℝ → ℝ} (hp:Continuous P) {B:ℝ} (h:P 0 = B)
    {F:ℕ → ℝ} (he: ∀ᶠ n:ℕ in atTop,P (n:ℝ)⁻¹ = F n) :
    Tendsto F atTop (𝓝 B):=by
  have hi:Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 (0:ℝ)):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [← h]
  exact ((hp.tendsto 0).comp hi).congr' he

/-- On each individual translate the active linear form is eventually
affine in the ray parameter. No uniform choice over a continuum is used. -/
private theorem active (y a:ℝ) (hy:0 < y) :
    ∀ᶠ n:ℕ in atTop,max ((n:ℝ)*y+a) 0 = (n:ℝ)*y+a:=by
  have h:Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (-a/y))] with n hn
  exact max_eq_left (by linarith [(div_le_iff₀ hy).mp hn])

private theorem frozen (y a:ℝ) (hy:y ≤ 0) :
    ∀ᶠ n:ℕ in atTop,max ((n:ℝ)*y+a) 0 = (if y = 0 then max a 0 else 0):=by
  rcases hy.eq_or_lt with h | h
  · simp [h]
  · filter_upwards [active (-y) (-a) (by linarith)] with n hn
    have hl:=le_max_right ((n:ℝ)*(-y)+ -a) 0
    rw [hn] at hl
    rw [if_neg h.ne,max_eq_right (by linarith: (n:ℝ)*y+a ≤ 0)]

private theorem expand_coord (v a:Caps s) (firstForm secondForm:Form s) (r n:ℕ) :
    coord firstForm secondForm r (n • v + a) =
      ((n:ℝ)*firstForm v + firstForm a) * max ((n:ℝ)*secondForm v + secondForm a) 0 ^ r:=by
  simp only [coord,map_add,map_nsmul]
  simp only [nsmul_eq_mul]

private theorem expand_zero (v:Caps s) (firstForm secondForm:Form s) (r n:ℕ) :
    coord firstForm secondForm r (n • v) = ((n:ℝ)*firstForm v + firstForm 0) * max ((n:ℝ)*secondForm v + secondForm 0) 0 ^ r:=by
  simpa only [add_zero] using expand_coord v 0 firstForm secondForm r n

private def rem₄ (x y u w t:ℝ):=
  (x*w^3 + 3*u*y*w^2)*t + u*w^3*t^2

private def rem₅ (x y u w t:ℝ):=
  (4*x*y*w^3 + 6*u*y^2*w^2)*t + (x*w^4 + 4*u*y*w^3)*t^2 + u*w^4*t^3

private def tail₅ (x y u w t:ℝ):= (x*w^4 + 4*u*y*w^3)*t + u*w^4*t^2

private def small (x u p t:ℝ):= (x + u*t)*p*t

/-- Polarized monomials for four and five jets. Taking firstForm = secondForm gives
the individual wall power. -/
def p₄ (v a b:Caps s) (firstForm secondForm:Form s):ℝ:=
  6 * ((firstForm a*secondForm b + firstForm b*secondForm a)*max (secondForm v) 0^2 + 2*firstForm v*max (secondForm v) 0*secondForm a*secondForm b)

def p₅ (v a b:Caps s) (firstForm secondForm:Form s):ℝ:=
  24 * ((firstForm a*secondForm b + firstForm b*secondForm a)*max (secondForm v) 0^3 + 3*firstForm v*max (secondForm v) 0^2*secondForm a*secondForm b)

def q₅ (v a b c:Caps s) (firstForm secondForm:Form s):ℝ:=
  24 * ((firstForm a*secondForm b*secondForm c + firstForm b*secondForm a*secondForm c + firstForm c*secondForm a*secondForm b)*max (secondForm v) 0^2 +
    2*firstForm v*max (secondForm v) 0*secondForm a*secondForm b*secondForm c)

theorem coord_four (v a b:Caps s) (firstForm secondForm:Form s) :
    PairLead 2 v a b (coord firstForm secondForm 3) (p₄ v a b firstForm secondForm):=by
  unfold PairLead p₄
  simp only [sq,add_assoc,expand_coord,expand_zero]
  rcases lt_or_ge 0 (secondForm v) with h | h
  · rw [max_eq_left h.le]
    let P:=fun t:ℝ => p₄ v a b firstForm secondForm +
      2*sq (fun u => rem₄ (firstForm v) (secondForm v) (firstForm u) (secondForm u) t) 0 a b
    refine inv_limit (P:=P) (by unfold P sq rem₄; fun_prop)
      (by simp [P,sq,rem₄,p₄,max_eq_left h.le]) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),active _ (secondForm (a+b)) h,
      active _ (secondForm 0) h,active _ (secondForm a) h,active _ (secondForm b) h] with n hn hab ho ha hb
    have hn' : (n:ℝ) ≠ 0:=by positivity
    rw [hab,ho,ha,hb]
    simp only [P,p₄,max_eq_left h.le,sq,zero_add,map_add,map_zero,rem₄,
      show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat]
    field_simp
    <;> ring
  · rw [max_eq_right h]
    let P:=fun t:ℝ => 2*sq (fun u => small (firstForm v) (firstForm u)
      ((if secondForm v = 0 then max (secondForm u) 0 else 0)^3) t) 0 a b
    refine inv_limit (P:=P) (by unfold P sq small; fun_prop) (by simp [P,sq,small]) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),frozen _ (secondForm (a+b)) h,
      frozen _ (secondForm 0) h,frozen _ (secondForm a) h,frozen _ (secondForm b) h] with n hn hab ho ha hb
    have hn' : (n:ℝ) ≠ 0:=by positivity
    rw [hab,ho,ha,hb]
    simp only [P,sq,zero_add,small,show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat]
    field_simp
    <;> ring

theorem coord_five (v a b:Caps s) (firstForm secondForm:Form s) :
    PairLead 3 v a b (coord firstForm secondForm 4) (p₅ v a b firstForm secondForm):=by
  unfold PairLead p₅
  simp only [sq,add_assoc,expand_coord,expand_zero]
  rcases lt_or_ge 0 (secondForm v) with h | h
  · rw [max_eq_left h.le]
    let P:=fun t:ℝ => p₅ v a b firstForm secondForm +
      6*sq (fun u => rem₅ (firstForm v) (secondForm v) (firstForm u) (secondForm u) t) 0 a b
    refine inv_limit (P:=P) (by unfold P sq rem₅; fun_prop)
      (by simp [P,sq,rem₅,p₅,max_eq_left h.le]) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),active _ (secondForm (a+b)) h,
      active _ (secondForm 0) h,active _ (secondForm a) h,active _ (secondForm b) h] with n hn hab ho ha hb
    have hn' : (n:ℝ) ≠ 0:=by positivity
    rw [hab,ho,ha,hb]
    simp only [P,p₅,max_eq_left h.le,sq,zero_add,map_add,map_zero,rem₅,
      show Nat.factorial 3 = 6 from rfl,Nat.cast_ofNat]
    field_simp
    <;> ring
  · rw [max_eq_right h]
    let P:=fun t:ℝ => 6*sq (fun u => small (firstForm v) (firstForm u)
      ((if secondForm v = 0 then max (secondForm u) 0 else 0)^4) t * t) 0 a b
    refine inv_limit (P:=P) (by unfold P sq small; fun_prop) (by simp [P,sq,small]) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),frozen _ (secondForm (a+b)) h,
      frozen _ (secondForm 0) h,frozen _ (secondForm a) h,frozen _ (secondForm b) h] with n hn hab ho ha hb
    have hn' : (n:ℝ) ≠ 0:=by positivity
    rw [hab,ho,ha,hb]
    simp only [P,sq,zero_add,small,show Nat.factorial 3 = 6 from rfl,Nat.cast_ofNat]
    field_simp
    <;> ring

theorem coord_triple (v a b c:Caps s) (firstForm secondForm:Form s) :
    TripleLead v a b c (coord firstForm secondForm 4) (q₅ v a b c firstForm secondForm):=by
  unfold TripleLead q₅
  simp only [cube,sq,add_assoc,expand_coord,expand_zero]
  rcases lt_or_ge 0 (secondForm v) with h | h
  · rw [max_eq_left h.le]
    let P:=fun t:ℝ => q₅ v a b c firstForm secondForm +
      2*cube (fun u => tail₅ (firstForm v) (secondForm v) (firstForm u) (secondForm u) t) 0 a b c
    refine inv_limit (P:=P) (by unfold P cube sq tail₅; fun_prop)
      (by simp [P,cube,sq,tail₅,q₅,max_eq_left h.le,add_assoc]) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),active _ (secondForm (c+(a+b))) h,
      active _ (secondForm c) h,active _ (secondForm (c+a)) h,active _ (secondForm (c+b)) h,
      active _ (secondForm (a+b)) h,active _ (secondForm 0) h,active _ (secondForm a) h,active _ (secondForm b) h]
      with n hn hcab hc hca hcb hab ho ha hb
    have hn' : (n:ℝ) ≠ 0:=by positivity
    rw [hcab,hc,hca,hcb,hab,ho,ha,hb]
    simp only [P,q₅,max_eq_left h.le,cube,sq,zero_add,map_add,map_zero,tail₅,
      show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat]
    field_simp
    <;> ring
  · rw [max_eq_right h]
    let P:=fun t:ℝ => 2*cube (fun u => small (firstForm v) (firstForm u)
      ((if secondForm v = 0 then max (secondForm u) 0 else 0)^4) t) 0 a b c
    refine inv_limit (P:=P) (by unfold P cube sq small; fun_prop) (by simp [P,cube,sq,small]) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),frozen _ (secondForm (c+(a+b))) h,
      frozen _ (secondForm c) h,frozen _ (secondForm (c+a)) h,frozen _ (secondForm (c+b)) h,
      frozen _ (secondForm (a+b)) h,frozen _ (secondForm 0) h,frozen _ (secondForm a) h,frozen _ (secondForm b) h]
      with n hn hcab hc hca hcb hab ho ha hb
    have hn' : (n:ℝ) ≠ 0:=by positivity
    rw [hcab,hc,hca,hcb,hab,ho,ha,hb]
    simp only [P,cube,sq,zero_add,add_assoc,small,
      show Nat.factorial 2 = 2 from rfl,Nat.cast_ofNat]
    field_simp
    <;> ring

private structure LinearPrice (L: (Caps s → ℝ) → ℝ → Prop):Prop where
  sub: ∀ {F G x y},L F x → L G y → L (fun u => F u - G u) (x-y)
  add: ∀ {F G x y},L F x → L G y → L (fun u => F u + G u) (x+y)
  mul: ∀ (z:ℝ) {F x},L F x → L (fun u => z * F u) (z*x)
  div: ∀ (z:ℝ) {F x},L F x → L (fun u => F u / z) (x/z)

private theorem pairLinear (d:ℕ) (v a b:Caps s) :
    LinearPrice (PairLead d v a b):=by
  constructor
  · intro F G x y h k
    unfold PairLead at *
    apply (h.sub k).congr'
    exact Eventually.of_forall fun n => by unfold sq; ring
  · intro F G x y h k
    unfold PairLead at *
    apply (h.add k).congr'
    exact Eventually.of_forall fun n => by unfold sq; ring
  · intro z F x h
    unfold PairLead at *
    apply (tendsto_const_nhds.mul h).congr'
    exact Eventually.of_forall fun n => by unfold sq; ring
  · intro z F x h
    unfold PairLead at *
    apply (h.div_const z).congr'
    exact Eventually.of_forall fun n => by unfold sq; ring

private theorem tripleLinear (v a b c:Caps s) :
    LinearPrice (TripleLead v a b c):=by
  constructor
  · intro F G x y h k
    unfold TripleLead at *
    apply (h.sub k).congr'
    exact Eventually.of_forall fun n => by unfold cube sq; ring
  · intro F G x y h k
    unfold TripleLead at *
    apply (h.add k).congr'
    exact Eventually.of_forall fun n => by unfold cube sq; ring
  · intro z F x h
    unfold TripleLead at *
    apply (tendsto_const_nhds.mul h).congr'
    exact Eventually.of_forall fun n => by unfold cube sq; ring
  · intro z F x h
    unfold TripleLead at *
    apply (h.div_const z).congr'
    exact Eventually.of_forall fun n => by unfold cube sq; ring

private theorem self_coord (firstForm:Form s) (r:ℕ) (a:Caps s) :
    coord firstForm firstForm (r+1) a = max (firstForm a) 0 ^ (r+2):=by
  unfold coord
  rcases le_total (firstForm a) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h,pow_succ' _ (r+1)]

def combine₄ (p:Form s → Form s → ℝ) (firstForm secondForm:Form s):ℝ:=
  (24*p firstForm secondForm - 11*p secondForm secondForm + 18*p (secondForm-firstForm) (secondForm-firstForm) -
    9*p (secondForm-2 • firstForm) (secondForm-2 • firstForm) + 2*p (secondForm-3 • firstForm) (secondForm-3 • firstForm)) / 864

def combine₅ (p:Form s → Form s → ℝ) (firstForm secondForm:Form s):ℝ:=
  (60*p firstForm secondForm - 25*p secondForm secondForm + 48*p (secondForm-firstForm) (secondForm-firstForm) -
    36*p (secondForm-2 • firstForm) (secondForm-2 • firstForm) + 16*p (secondForm-3 • firstForm) (secondForm-3 • firstForm) -
    3*p (secondForm-4 • firstForm) (secondForm-4 • firstForm)) / 34560

private theorem eval₄ (firstForm secondForm:Form s) (a:Caps s) (hy:0 ≤ secondForm a) :
    combine₄ (fun A B => coord A B 3 a) firstForm secondForm = v₄ (firstForm a) (secondForm a):=by
  unfold combine₄ v₄
  simp only []
  rw [self_coord secondForm 2,self_coord (secondForm-firstForm) 2,self_coord (secondForm-2 • firstForm) 2,
    self_coord (secondForm-3 • firstForm) 2]
  simp only [coord,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,
    Nat.cast_ofNat,max_eq_left hy]
  ring

private theorem eval₅ (firstForm secondForm:Form s) (a:Caps s) :
    combine₅ (fun A B => coord A B 4 a) firstForm secondForm = v₅ (firstForm a) (secondForm a):=by
  unfold combine₅ v₅
  simp only []
  rw [self_coord secondForm 3,self_coord (secondForm-firstForm) 3,self_coord (secondForm-2 • firstForm) 3,
    self_coord (secondForm-3 • firstForm) 3,self_coord (secondForm-4 • firstForm) 3]
  simp only [coord,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

def pol4 (v a b:Caps 2):=combine₄ (p₄ v a b) (axis 0) (axis 1)

def subtractLast (p:Form 3 → Form 3 → ℝ):=
  combine₅ p (axis 0) (axis 1) - combine₅ p (axis 0 - axis 2) (axis 1 - 4 • axis 2)

def pol5 (v a b:Caps 3):=subtractLast (p₅ v a b)
def pol5Third (v a b c:Caps 3):=subtractLast (q₅ v a b c)
def vol5 (a:Caps 3):=subtractLast (fun firstForm secondForm => coord firstForm secondForm 4 a)

theorem polar_four (v a b:Caps 2):PairLead 2 v a b four.vol (pol4 v a b):=by
  have h:four.vol = fun u =>
      combine₄ (fun firstForm secondForm:Form 2 => coord firstForm secondForm 3 u) (axis 0) (axis 1):=by
    funext u
    rw [four_volume,eval₄ _ _ _ (show 0 ≤ (u 1:ℝ) from Nat.cast_nonneg _)]
    rfl
  rw [h]
  have L:=pairLinear 2 v a b
  have r:=coord_four v a b
  let firstForm:Form 2:=axis 0
  let secondForm:Form 2:=axis 1
  exact L.div 864 (L.add (L.sub (L.add (L.sub (L.mul 24 (r firstForm secondForm))
    (L.mul 11 (r secondForm secondForm))) (L.mul 18 (r (secondForm-firstForm) (secondForm-firstForm))))
    (L.mul 9 (r (secondForm-2 • firstForm) (secondForm-2 • firstForm)))) (L.mul 2 (r (secondForm-3 • firstForm) (secondForm-3 • firstForm))))

theorem vol5_eq (a:Caps 3) (h:a 2 ≤ a 0):five.vol a = vol5 a:=by
  rw [five_volume a h]
  unfold vol5 subtractLast
  rw [eval₅,eval₅]
  simp [axis,nsmul_eq_mul]

private theorem polar₅ {L: (Caps 3 → ℝ) → ℝ → Prop} (lin:LinearPrice L)
    (p:Form 3 → Form 3 → ℝ) (r: ∀ firstForm secondForm,L (coord firstForm secondForm 4) (p firstForm secondForm)) :
    L vol5 (subtractLast p):=by
  have e (firstForm secondForm:Form 3) :
      L (fun u => combine₅ (fun A B => coord A B 4 u) firstForm secondForm) (combine₅ p firstForm secondForm):=
    lin.div 34560 (lin.sub (lin.add (lin.sub (lin.add (lin.sub
      (lin.mul 60 (r firstForm secondForm)) (lin.mul 25 (r secondForm secondForm))) (lin.mul 48 (r (secondForm-firstForm) (secondForm-firstForm))))
      (lin.mul 36 (r (secondForm-2 • firstForm) (secondForm-2 • firstForm)))) (lin.mul 16 (r (secondForm-3 • firstForm) (secondForm-3 • firstForm))))
      (lin.mul 3 (r (secondForm-4 • firstForm) (secondForm-4 • firstForm))))
  exact lin.sub (e (axis 0) (axis 1)) (e (axis 0 - axis 2) (axis 1 - 4 • axis 2))

def Feasible (a:Caps 3):=a 2 ≤ a 0
theorem Feasible.add {a b:Caps 3} (ha:Feasible a) (hb:Feasible b):Feasible (a+b):=
  Nat.add_le_add ha hb
theorem Feasible.scale {a:Caps 3} (ha:Feasible a) (n:ℕ):Feasible (n • a):=
  Nat.mul_le_mul_left n ha

theorem sq_five {t a b:Caps 3} (ht:Feasible t) (ha:Feasible a) (hb:Feasible b) :
    sq five.vol t a b = sq vol5 t a b:=by
  unfold sq
  rw [vol5_eq _ ((ht.add ha).add hb),vol5_eq _ ht,vol5_eq _ (ht.add hb),vol5_eq _ (ht.add ha)]

theorem polar_five {v a b:Caps 3} (hv:Feasible v) (ha:Feasible a) (hb:Feasible b) :
    PairLead 3 v a b five.vol (pol5 v a b):=by
  have h:=polar₅ (pairLinear 3 v a b) _ (coord_five v a b)
  unfold PairLead at *
  apply h.congr'
  exact Eventually.of_forall fun n => by simp only [sq_five (hv.scale n) ha hb]

theorem polar_triple {v a b c:Caps 3} (hv:Feasible v) (ha:Feasible a)
    (hb:Feasible b) (hc:Feasible c) :
    TripleLead v a b c five.vol (pol5Third v a b c):=by
  have h:=polar₅ (tripleLinear v a b c) _ (coord_triple v a b c)
  unfold TripleLead at *
  apply h.congr'
  exact Eventually.of_forall fun n => by
    unfold cube
    simp only [sq_five ((hv.scale n).add hc) ha hb,sq_five (hv.scale n) ha hb]


end
end Koala6979.Proof04
