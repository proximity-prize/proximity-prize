import ProximityPrize.SubmissionLower.ShoreGrid

set_option linter.all false
set_option Elab.async false

section UnitUplandFold
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

theorem short_columns {d a w L n : ℕ} (hd : 0 < d) :
    volume a w w w L d n = volume (min a (n/d)) w w w L d n := by
  symm
  unfold volume
  apply sum_subset
  · intro x hx
    rw [tile] at hx ⊢
    exact ⟨le_trans hx.1 (min_le_left ..),hx.2⟩
  intro x hx hy
  rw [tile] at hx hy
  have ht : ¬ x.degree ≤ n/d := fun he => hy ⟨le_min hx.1 he,hx.2⟩
  rw [Nat.le_div_iff_mul_le hd,mul_comm] at ht
  exact Nat.sub_eq_zero_of_le (le_of_not_ge ht)

def cutFee (d L b u a w y r m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  let v := min (a-b) ((n-L)/d)
  let c := a+w-y
  decide (0<d ∧ d*a≤n ∧
    easy a w (a+w-c) 0 ∧ easy v (w-u) (v+(w-u)-(c-r)) 0 ∧
    262144*δ+(n-L)*valueCount v (w-u) (w-u) (w-u) (c-r)+d*valueDegree a w w w c <
    n*valueCount a w w w c + d*valueDegree v (w-u) (w-u) (w-u) (c-r))

theorem cutFee_sound (h : cutFee d L b u a w y r m e δ=true) :
    advantage b u a w y r d (Contact.limitAt d L m e) L δ := by
  simp only [cutFee,decide_eq_true_eq] at h
  obtain ⟨hd,ha,h₁,h₂,hn⟩ := h
  have hv : d*min (a-b) ((Contact.limitAt d L m e-L)/d) ≤ Contact.limitAt d L m e-L := by
    rw [mul_comm,←Nat.le_div_iff_mul_le hd]
    exact min_le_right ..
  have h₃ := column_identity ha h₁
  have h₄ := column_identity hv h₂
  unfold advantage
  rw [short_columns (a:=a-b) hd]
  omega

def cutInterval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178315 ∧ e*(l+178315-d)+l≤m*178315) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178314)/178315
    Contact.Tight d b u n a w t ∧ Contact.limitAt d i m e ≤ t*178315)) &&
  meter b u a w y r m e δ &&
  cutFee d i b u a w y r m e δ && cutFee d l b u a w y r m e δ

theorem cutInterval_sound (h : cutInterval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.RidgeSupply d b u n r j := by
  simp only [cutInterval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  obtain ⟨htight,hi'⟩ := hb
  refine ⟨_,_,_,_,_,_,_,hm,?_,htight,le_trans ?_ hi'⟩
  case refine_2 =>
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hi _) _)) _
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (cutFee_sound h₁) (cutFee_sound h₂)


def cutList (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => decide (hi < i)
  | i,hi,t::ts => cutInterval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      cutList d b u n r (t.edge+1) hi ts

theorem cutList_sound {ts : List SlopeStep} (h : cutList d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.RidgeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [cutList,decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [cutList,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact cutInterval_sound h.1 hi hj
    exact ih h.2 (by omega)

end Aster71.Biv
end
end
end UnitUplandFold

section UnitUplandRapid
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}


def quickMin (a b : ℕ) := match Nat.ble a b with
  | true => a
  | false => b

theorem quickMin_eq (a b : ℕ) : quickMin a b = min a b := by
  by_cases h : a≤b
  · rw [quickMin,Nat.ble_eq.mpr h,min_eq_left h]
  · have hh : Nat.ble a b=false := Bool.eq_false_iff.mpr fun hxy => h (Nat.ble_eq.mp hxy)
    rw [quickMin,hh,min_eq_right (by omega)]

def quickSum (a b c d e f n : ℕ) :=
  let s := Nat.mul n (Nat.sub n 1)
  let p := Nat.mul s (Nat.sub (Nat.mul 2 n) 1)
  let g := Nat.mul (Nat.mul 15 s) s
  Nat.sub (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mul (Nat.mul 60 n) a) d) (Nat.mul (Nat.mul (Nat.mul 30 s) b) d))
    (Nat.mul (Nat.mul 10 p) (Nat.add (Nat.mul a f) (Nat.mul c d))))
    (Nat.mul (Nat.mul g b) f))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p) (Nat.sub (Nat.mul 3 s) 1)) c) f))
    (Nat.mul e (Nat.add (Nat.add (Nat.mul (Nat.mul 30 s) a) (Nat.mul (Nat.mul 10 p) b)) (Nat.mul g c)))

theorem quickSum_eq (a b c d e f n : ℕ) : quickSum a b c d e f n = rowNumerator a b c d e f n := rfl

def quickRow (n v x r : ℕ) :=
  let t := Nat.sub x (Nat.mul v r)
  let q := Nat.div t 4
  let a := Nat.add (Nat.div r 2) 1
  let b := Nat.add (Nat.div (Nat.add r 1) 2) 1
  let d := Nat.sub t (Nat.mul 2 q)
  quickSum (Nat.mul a b) (Nat.mul 2 (Nat.add a b)) 4 (Nat.mul (Nat.add q 1) d)
    (Nat.mul v (Nat.add d (Nat.mul 2 (Nat.add q 1)))) (Nat.mul 2 (Nat.pow v 2))
    (quickMin (Nat.div (Nat.sub (Nat.add n 3) r) 4) (Nat.add (Nat.div q v) 1))

theorem quickRow_eq (n v x r : ℕ) : quickRow n v x r = ticketRow n v x r := by
  unfold quickRow ticketRow
  simp only [quickSum_eq,quickMin_eq]
  rfl

def quickSpan (n v x : ℕ) :=
  Nat.div (Nat.add (Nat.add (quickRow n v x 0) (quickRow n v x 2))
    (Nat.add (quickRow n v x 1) (quickRow n v x 3))) 60

theorem quickSpan_eq (n v x : ℕ) : quickSpan n v x = fastSpan n v x := by
  simp only [quickSpan,quickRow_eq]
  rfl

def quickLine (a w y m : ℕ) := fastLine a w y m

theorem quickLine_eq (a w y m : ℕ) : quickLine a w y m = fastLine a w y m := rfl

def easyN (a w y m : ℕ) :=
  Nat.ble (Nat.mul 2 w) a && Nat.ble (Nat.mul 2 y) w &&
    Nat.ble (Nat.add (Nat.mul 3 m) (Nat.mul 5 y)) (Nat.add (Nat.mul 3 a) w)
theorem easyN_eq (a w y m : ℕ) : easyN a w y m = true ↔ easy a w y m := by
  simp only [easyN,Bool.and_eq_true,Nat.ble_eq,and_assoc]
  rfl

def testN (b u a w y l t j δ : ℕ) :=
  let A := Nat.sub a b
  let W := Nat.sub w u
  let T := Nat.sub t j
  let G := Nat.add b u
  let z := quickMin y (Nat.div (Nat.sub (Nat.add (Nat.mul 3 A) W) (Nat.mul 3 t)) 5)
  let v := Nat.sub (Nat.add z l) G
  let cost := quickLine A W v T
  let supply := Nat.add (quickLine a w z t) δ
  Nat.ble G (Nat.add l z) && easyN a w z t && easyN A W v T &&
    Nat.ble cost supply && Nat.ble w a && Nat.ble W A &&
    Nat.ble (costFast a w t) (Nat.add (Nat.sub supply cost) (costFast A W T))

theorem testN_true (b u a w y l t j δ : ℕ) : testN b u a w y l t j δ = true ↔
    testOrder b u a w y l t j δ = true := by
  simp only [testN,testOrder,step,Bevel.Flat.bulkTest,Bool.and_eq_true,easyN_eq,Nat.ble_eq,
    quickMin_eq,quickLine_eq,decide_eq_true_eq,and_assoc]
  rfl

def fastMeter (b u a w y r m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ r≤a+w-y) && hotTest (a-b) (w-u) m &&
  Flat.check (fun j => testN b u a w y r (Nat.sub m (Nat.mul e j)) j δ) (b+u+1)
theorem fastMeter_sound (h : fastMeter b u a w y r m e δ=true) :
    meter b u a w y r m e δ=true := by
  have he : (fun j => testN b u a w y r (Nat.sub m (Nat.mul e j)) j δ) =
      fun j => testOrder b u a w y r (m-e*j) j δ := by
    funext j
    exact Bool.eq_iff_iff.mpr (testN_true ..)
  rw [fastMeter,he] at h
  exact h

def fastInterval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178315 ∧ e*(l+178315-d)+l≤m*178315) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178314)/178315
    Contact.Tight d b u n a w t ∧ Contact.limitAt d i m e ≤ t*178315)) &&
  fastMeter b u a w y r m e δ &&
  cutFee d i b u a w y r m e δ && cutFee d l b u a w y r m e δ

theorem fastInterval_sound (h : fastInterval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.RidgeSupply d b u n r j := by
  simp only [fastInterval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  obtain ⟨htight,hi'⟩ := hb
  refine ⟨_,_,_,_,_,_,_,fastMeter_sound hm,?_,htight,le_trans ?_ hi'⟩
  case refine_2 =>
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hi _) _)) _
  obtain ⟨p,q,hp,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hj := h₃.mono hl
  have hx := hg.limits (OnLine.fixed p q d) ha hj h₃
  have he := hx.sub hg ha.limit hj.limit h₃.limit
  have ht {k : ℕ} (hk : k≤l) : d*a≤Contact.limitAt d k m e :=
    hd.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
      (Nat.add_le_add_right hk _) _)) _)
  have hr := (OnLine.fixed p q (262144*δ)).below.add
    (he.volume_hi (a-b) (w-u) (a+w-y-r) d)
  exact hr.strict (hx.volume_eq (w:=w) (a+w-y) (ht (hi.trans hl)) (ht hl) hd) hp
    (cutFee_sound h₁) (cutFee_sound h₂)


def rapidRows (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => decide (hi < i)
  | i,hi,t::ts => fastInterval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      rapidRows d b u n r (t.edge+1) hi ts

theorem rapidRows_sound {ts : List SlopeStep} (h : rapidRows d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.RidgeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [rapidRows,decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [rapidRows,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact fastInterval_sound h.1 hi hj
    exact ih h.2 (by omega)

end Aster71.Biv
end
end
end UnitUplandRapid

section UnitMapleRidge0
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Biv
private theorem rise14at24g0 : rapidRows 132104 24 14 180000000000000000 24 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,745,3213571,127689920371694⟩,
  ⟨7435,2872,6565,57,747,3256262,127946988719840⟩,
  ⟨7407,2879,6558,57,749,3298954,128202379471406⟩,
  ⟨7379,2886,6551,57,750,3341645,128456408035236⟩,
  ⟨7351,2893,6545,57,752,3384337,128759379486330⟩,
  ⟨7324,2900,6538,57,754,3427028,129014863772842⟩,
  ⟨7298,2907,6513,56,756,3469719,129333855306434⟩,
  ⟨7271,2914,6507,56,758,3512410,129639545081893⟩] = true := by decide +kernel
private theorem rise14at24g1 : rapidRows 132104 24 14 180000000000000000 25 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,745,3213571,127694662206938⟩,
  ⟨7435,2872,6565,57,747,3256262,127951993219920⟩,
  ⟨7407,2879,6558,57,1065,3298954,128085236284275⟩,
  ⟨7379,2886,6551,57,750,3341645,128461922937036⟩,
  ⟨7351,2893,6545,57,752,3384337,128764694031650⟩,
  ⟨7324,2900,6519,56,754,3427028,129031483238408⟩,
  ⟨7298,2907,6513,56,756,3469719,129339204859006⟩,
  ⟨7271,2914,6507,56,758,3512410,129645171825312⟩] = true := by decide +kernel
private theorem rise14at24g2 : rapidRows 132104 24 14 180000000000000000 26 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127594535188186⟩,
  ⟨7435,2872,6565,57,1063,3256262,127846374403374⟩,
  ⟨7407,2879,6558,57,1065,3298954,128096801728371⟩,
  ⟨7379,2886,6551,57,1068,3341645,128347692856261⟩,
  ⟨7351,2893,6545,57,752,3384337,128770017362250⟩,
  ⟨7324,2900,6519,56,754,3427028,129036584322942⟩,
  ⟨7298,2907,6513,56,756,3469719,129344580312698⟩,
  ⟨7271,2914,6507,56,758,3512410,129650825562368⟩] = true := by decide +kernel
private theorem rise14at24g3 : rapidRows 132104 24 14 180000000000000000 27 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127604806728437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127857321691869⟩,
  ⟨7407,2879,6558,57,1065,3298954,128108412306036⟩,
  ⟨7379,2886,6551,57,1068,3341645,128358683457597⟩,
  ⟨7351,2893,6545,57,1070,3384337,128659191988746⟩,
  ⟨7324,2900,6519,56,754,3427028,129041710316472⟩,
  ⟨7298,2907,6513,56,756,3469719,129349964392388⟩,
  ⟨7271,2914,6507,56,758,3512410,129656488950868⟩] = true := by decide +kernel
private theorem rise14at24g4 : rapidRows 132104 24 14 180000000000000000 28 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127615119561437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127868268980364⟩,
  ⟨7407,2879,6558,57,1065,3298954,128120022883701⟩,
  ⟨7379,2886,6551,57,1068,3341645,128369717500045⟩,
  ⟨7351,2893,6545,57,1070,3384337,128670893229586⟩,
  ⟨7324,2900,6538,57,1073,3427028,128922192674547⟩,
  ⟨7298,2907,6513,56,756,3469719,129355374489201⟩,
  ⟨7271,2914,6507,56,1078,3512410,129540909304818⟩] = true := by decide +kernel
private theorem rise14at24g5 : rapidRows 132104 24 14 180000000000000000 29 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127625432394437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127879259581700⟩,
  ⟨7407,2879,6558,57,1065,3298954,128131678726776⟩,
  ⟨7379,2886,6551,57,1068,3341645,128381916654478⟩,
  ⟨7351,2893,6545,57,1070,3384337,128682640000546⟩,
  ⟨7324,2900,6538,57,1073,3427028,128934638472075⟩,
  ⟨7298,2907,6513,56,1076,3469719,129250995776866⟩,
  ⟨7271,2914,6507,56,1078,3512410,129553402787394⟩] = true := by decide +kernel
private theorem rise14at24g6 : rapidRows 132104 24 14 180000000000000000 30 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127635786644437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127890250183036⟩,
  ⟨7407,2879,6558,57,1065,3298954,128143334569851⟩,
  ⟨7379,2886,6551,57,1068,3341645,128394314903461⟩,
  ⟨7351,2893,6545,57,1070,3384337,128694386771506⟩,
  ⟨7324,2900,6519,56,1073,3427028,128958265845394⟩,
  ⟨7298,2907,6513,56,1076,3469719,129262834006676⟩,
  ⟨7271,2914,6507,56,1078,3512410,129565944092044⟩] = true := by decide +kernel
private theorem rise14at24g7 : rapidRows 132104 24 14 180000000000000000 31 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127646140894437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127901284225484⟩,
  ⟨7407,2879,6558,57,1065,3298954,128155035810691⟩,
  ⟨7379,2886,6551,57,1068,3341645,128406713152444⟩,
  ⟨7351,2893,6545,57,1070,3384337,128706179205456⟩,
  ⟨7324,2900,6519,56,1073,3427028,128969430984354⟩,
  ⟨7298,2907,6513,56,1076,3469719,129274672236486⟩,
  ⟨7271,2914,6507,56,1078,3512410,129578485396694⟩] = true := by decide +kernel
private theorem rise14at24g8 : rapidRows 132104 24 14 180000000000000000 32 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127656536686187⟩,
  ⟨7435,2872,6565,57,1063,3256262,127912318267932⟩,
  ⟨7407,2879,6558,57,1065,3298954,128166737051531⟩,
  ⟨7379,2886,6551,57,1068,3341645,128419158949972⟩,
  ⟨7351,2893,6545,57,1070,3384337,128718414872649⟩,
  ⟨7324,2900,6519,56,1073,3427028,128980640080554⟩,
  ⟨7298,2907,6513,56,1076,3469719,129286556395542⟩,
  ⟨7271,2914,6507,56,1078,3512410,129591074660444⟩] = true := by decide +kernel
private theorem rise14at24g9 : rapidRows 132104 24 14 180000000000000000 33 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127666932477937⟩,
  ⟨7435,2872,6565,57,1063,3256262,127923395880270⟩,
  ⟨7407,2879,6558,57,1065,3298954,128178483822491⟩,
  ⟨7379,2886,6551,57,1068,3341645,128431604747500⟩,
  ⟨7351,2893,6525,56,1070,3384337,128684256706591⟩,
  ⟨7324,2900,6519,56,1073,3427028,128991849176754⟩,
  ⟨7298,2907,6513,56,1076,3469719,129298440554598⟩,
  ⟨7271,2914,6507,56,1078,3512410,129603663924194⟩] = true := by decide +kernel
private theorem rise14at24g10 : rapidRows 132104 24 14 180000000000000000 34 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127677369936187⟩,
  ⟨7435,2872,6565,57,1063,3256262,127934473492608⟩,
  ⟨7407,2879,6558,57,1065,3298954,128190230593451⟩,
  ⟨7379,2886,6532,56,1068,3341645,128436314528141⟩,
  ⟨7351,2893,6525,56,1070,3384337,128694819916342⟩,
  ⟨7324,2900,6519,56,1073,3427028,129003102359989⟩,
  ⟨7298,2907,6513,56,1076,3469719,129310370776286⟩,
  ⟨7271,2914,6507,56,1078,3512410,129616301284594⟩] = true := by decide +kernel
private theorem rise14at24g11 : rapidRows 132104 24 14 180000000000000000 35 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127687807394437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127945594803614⟩,
  ⟨7407,2879,6558,57,1065,3298954,128202023027401⟩,
  ⟨7379,2886,6532,56,1068,3341645,128447479667101⟩,
  ⟨7351,2893,6525,56,1070,3384337,128705425294595⟩,
  ⟨7324,2900,6519,56,1073,3427028,129014355543224⟩,
  ⟨7298,2907,6513,56,1076,3469719,129322300997974⟩,
  ⟨7271,2914,6507,56,1078,3512410,129628938644994⟩] = true := by decide +kernel
private theorem rise14at24g12 : rapidRows 132104 24 14 180000000000000000 36 (132104*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127698286644437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127956716114620⟩,
  ⟨7407,2879,6558,57,1065,3298954,128213815461351⟩,
  ⟨7379,2886,6532,56,1068,3341645,128458688763301⟩,
  ⟨7351,2893,6525,56,1070,3384337,128717036162500⟩,
  ⟨7324,2900,6519,56,1073,3427028,129025652943289⟩,
  ⟨7298,2907,6513,56,1076,3469719,129334277416197⟩,
  ⟨7271,2914,6507,56,1078,3512410,129641624239594⟩] = true := by decide +kernel
private theorem rise14at24g13 : rapidRows 132104 24 14 180000000000000000 37 (132104*24) 3512410 [
  ⟨7626,2820,6688,56,1382,3256262,130132147974432⟩,
  ⟨7626,2857,6702,56,1400,3298954,134136892921910⟩,
  ⟨7626,2876,6734,57,1409,3341645,136513188127306⟩,
  ⟨7606,2887,6734,57,1415,3384337,137515595677413⟩,
  ⟨7324,2900,6519,56,1073,3427028,129036950343354⟩,
  ⟨7298,2907,6513,56,1076,3469719,129346253834420⟩,
  ⟨7271,2914,6507,56,1078,3512410,129654309834194⟩] = true := by decide +kernel
private theorem rise14at24g14 : rapidRows 132104 24 14 180000000000000000 38 (132104*24) 3512410 [
  ⟨7626,2820,6688,56,1382,3256262,130147659643354⟩,
  ⟨7626,2857,6715,56,1400,3341645,134790608372771⟩,
  ⟨7606,2887,6728,56,1415,3427028,138200005000299⟩,
  ⟨7549,2902,6713,56,1422,3512410,138824571097543⟩] = true := by decide +kernel

theorem rise14at24 : Contact.RidgeGrid 132104 24 14 180000000000000000 := by
  refine split_ridge (l:=3512410) (by decide +kernel) ?_ (ts:=[
  ⟨6796,2854,6114,54,3515931,108415137471554⟩,
  ⟨6796,2854,6116,54,3522973,108502612947701⟩,
  ⟨6796,2854,6119,54,3537057,108633891665746⟩,
  ⟨6796,2854,6123,54,3551141,108809052172844⟩,
  ⟨6796,2854,6128,54,3565224,109028199102416⟩,
  ⟨6796,2854,6132,54,3579308,109203673575237⟩,
  ⟨6223,2614,5609,49,3593392,76875009751730⟩,
  ⟨6223,2614,5616,49,3621559,77112010037310⟩,
  ⟨6223,2614,5623,49,3649727,77349367840507⟩,
  ⟨6223,2614,5631,49,3677894,77621071085422⟩,
  ⟨6223,2614,5639,49,3706062,77893239994373⟩,
  ⟨6796,2854,6155,53,3734229,111133721371995⟩,
  ⟨6796,2854,6169,53,3790564,111756313146276⟩,
  ⟨6796,2854,6185,53,3846899,112469917606462⟩,
  ⟨6223,2614,5668,48,3903234,79622549776783⟩,
  ⟨5559,2446,5101,44,3959569,55911048231787⟩,
  ⟨6045,2660,5566,48,4015904,78778706707551⟩,
  ⟨6045,2660,5582,48,4072238,79337368251305⟩,
  ⟨6601,2904,6113,52,4184908,114060938634308⟩,
  ⟨6045,2660,5612,47,4297578,81218620542455⟩,
  ⟨4796,2206,4493,38,4410248,35575796834107⟩,
  ⟨6398,3199,6084,53,4522917,135530178304823⟩,
  ⟨6398,3199,6118,53,4635587,137398565824918⟩,
  ⟨6398,3199,6124,52,4748257,139172218803684⟩,
  ⟨6398,3199,6181,52,4973596,142383266014597⟩,
  ⟨6398,3199,6185,50,5198936,145806970800360⟩,
  ⟨5929,3320,5871,49,5424275,139326498782466⟩,
  ⟨5461,3440,5533,46,5874954,133517106265726⟩,
  ⟨5461,3440,5576,44,6325633,140017195972938⟩,
  ⟨5089,3537,5338,42,6776312,135940024225439⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at24g0 hj hj'
  · exact rapidRows_sound rise14at24g1 hj hj'
  · exact rapidRows_sound rise14at24g2 hj hj'
  · exact rapidRows_sound rise14at24g3 hj hj'
  · exact rapidRows_sound rise14at24g4 hj hj'
  · exact rapidRows_sound rise14at24g5 hj hj'
  · exact rapidRows_sound rise14at24g6 hj hj'
  · exact rapidRows_sound rise14at24g7 hj hj'
  · exact rapidRows_sound rise14at24g8 hj hj'
  · exact rapidRows_sound rise14at24g9 hj hj'
  · exact rapidRows_sound rise14at24g10 hj hj'
  · exact rapidRows_sound rise14at24g11 hj hj'
  · exact rapidRows_sound rise14at24g12 hj hj'
  · exact rapidRows_sound rise14at24g13 hj hj'
  · exact rapidRows_sound rise14at24g14 hj hj'
private theorem rise14at29g0 : rapidRows 132104 29 14 180000000000000000 29 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,490,3962609,68841880738431⟩,
  ⟨5951,2513,5479,46,488,4093738,69008380867180⟩] = true := by decide +kernel
private theorem rise14at29g1 : rapidRows 132104 29 14 180000000000000000 30 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,570,3962609,68830851664361⟩,
  ⟨5951,2513,5479,46,513,4093738,69006220269752⟩] = true := by decide +kernel
private theorem rise14at29g2 : rapidRows 132104 29 14 180000000000000000 31 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,515,3962609,68841789893859⟩,
  ⟨5951,2513,5479,46,594,4093738,68994152516966⟩] = true := by decide +kernel
private theorem rise14at29g3 : rapidRows 132104 29 14 180000000000000000 32 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,595,3962609,68831788956951⟩,
  ⟨5951,2513,5479,46,538,4093738,69006615948905⟩] = true := by decide +kernel
private theorem rise14at29g4 : rapidRows 132104 29 14 180000000000000000 33 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,675,3962609,68820849004428⟩,
  ⟨5951,2513,5479,46,619,4093738,68995893143715⟩] = true := by decide +kernel
private theorem rise14at29g5 : rapidRows 132104 29 14 180000000000000000 34 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,755,3962609,68809377513271⟩,
  ⟨5951,2513,5479,46,699,4093738,68984556008765⟩] = true := by decide +kernel
private theorem rise14at29g6 : rapidRows 132104 29 14 180000000000000000 35 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,835,3962609,68797776212961⟩,
  ⟨5951,2513,5479,46,779,4093738,68972901375883⟩] = true := by decide +kernel
private theorem rise14at29g7 : rapidRows 132104 29 14 180000000000000000 36 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,915,3962609,68786326688171⟩,
  ⟨5951,2513,5479,46,860,4093738,68961133221380⟩] = true := by decide +kernel
private theorem rise14at29g8 : rapidRows 132104 29 14 180000000000000000 37 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,995,3962609,68775236129905⟩,
  ⟨5951,2513,5479,46,940,4093738,68950045516512⟩] = true := by decide +kernel
private theorem rise14at29g9 : rapidRows 132104 29 14 180000000000000000 38 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,1075,3962609,68764741852673⟩,
  ⟨5951,2513,5479,46,1021,4093738,68939318973592⟩] = true := by decide +kernel
private theorem rise14at29g10 : rapidRows 132104 29 14 180000000000000000 39 (132104*29) 4093738 [
  ⟨6023,2499,5498,46,1155,3962609,68755294527081⟩,
  ⟨5951,2513,5479,46,1101,4093738,68929747356742⟩] = true := by decide +kernel
private theorem rise14at29g11 : rapidRows 132104 29 14 180000000000000000 40 (132104*29) 4093738 [
  ⟨5812,2411,5330,44,1044,4093738,60524399282028⟩] = true := by decide +kernel
private theorem rise14at29g12 : rapidRows 132104 29 14 180000000000000000 41 (132104*29) 4093738 [
  ⟨5812,2411,5330,44,1181,4093738,60504272727174⟩] = true := by decide +kernel
private theorem rise14at29g13 : rapidRows 132104 29 14 180000000000000000 42 (132104*29) 4093738 [
  ⟨6023,2499,5509,45,1225,4093738,69815096141859⟩] = true := by decide +kernel
private theorem rise14at29g14 : rapidRows 132104 29 14 180000000000000000 43 (132104*29) 4093738 [
  ⟨6165,2471,5614,45,1211,4093738,71534924444838⟩] = true := by decide +kernel

theorem rise14at29 : Contact.RidgeGrid 132104 29 14 180000000000000000 := by
  refine split_ridge (l:=4093738) (by decide +kernel) ?_ (ts:=[
  ⟨5787,2546,5334,45,4101231,66995329763857⟩,
  ⟨5787,2546,5336,45,4116217,67057263067588⟩,
  ⟨5974,2509,5479,45,4131203,69529594179316⟩,
  ⟨5787,2546,5352,45,4191147,67555212035710⟩,
  ⟨5787,2546,5367,45,4251092,68023654113131⟩,
  ⟨5787,2546,5383,45,4311036,68525043710849⟩,
  ⟨5497,2419,5118,42,4430926,56410027685679⟩,
  ⟨5611,2581,5282,44,4550815,67948387825289⟩,
  ⟨5611,2581,5283,43,4670704,68800182016313⟩,
  ⟨5611,2581,5312,43,4790593,69735570086707⟩,
  ⟨5288,2644,5094,42,5030372,66799927540170⟩,
  ⟨5288,2644,5119,41,5270150,68543585797185⟩,
  ⟨4868,2726,4800,39,5509928,63871675716931⟩,
  ⟨4868,2726,4819,38,5749706,65537093568465⟩,
  ⟨4456,2807,4533,36,6229263,61480301167743⟩,
  ⟨4456,2807,4592,35,6708819,64619984846824⟩,
  ⟨4130,2870,4390,32,7667932,63676485294492⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at29g0 hj hj'
  · exact rapidRows_sound rise14at29g1 hj hj'
  · exact rapidRows_sound rise14at29g2 hj hj'
  · exact rapidRows_sound rise14at29g3 hj hj'
  · exact rapidRows_sound rise14at29g4 hj hj'
  · exact rapidRows_sound rise14at29g5 hj hj'
  · exact rapidRows_sound rise14at29g6 hj hj'
  · exact rapidRows_sound rise14at29g7 hj hj'
  · exact rapidRows_sound rise14at29g8 hj hj'
  · exact rapidRows_sound rise14at29g9 hj hj'
  · exact rapidRows_sound rise14at29g10 hj hj'
  · exact rapidRows_sound rise14at29g11 hj hj'
  · exact rapidRows_sound rise14at29g12 hj hj'
  · exact rapidRows_sound rise14at29g13 hj hj'
  · exact rapidRows_sound rise14at29g14 hj hj'
private theorem rise13at31g0 : rapidRows 132104 31 13 195000000000000000 31 (132104*31) 4337454 [
  ⟨6132,2761,5764,51,585,4216587,86650242490913⟩,
  ⟨6285,2873,5919,52,557,4277021,99381853921441⟩,
  ⟨6250,2879,5911,52,559,4337454,99462822673657⟩] = true := by decide +kernel
private theorem rise13at31g1 : rapidRows 132104 31 13 195000000000000000 32 (132104*31) 4337454 [
  ⟨6355,2862,6013,53,698,4337454,101491602017285⟩] = true := by decide +kernel
private theorem rise13at31g2 : rapidRows 132104 31 13 195000000000000000 33 (132104*31) 4337454 [
  ⟨6355,2862,6013,53,790,4337454,101466173893232⟩] = true := by decide +kernel
private theorem rise13at31g3 : rapidRows 132104 31 13 195000000000000000 34 (132104*31) 4337454 [
  ⟨6355,2862,6013,53,881,4337454,101440301142426⟩] = true := by decide +kernel
private theorem rise13at31g4 : rapidRows 132104 31 13 195000000000000000 35 (132104*31) 4337454 [
  ⟨6355,2862,6013,53,819,4337454,101474661610695⟩] = true := by decide +kernel
private theorem rise13at31g5 : rapidRows 132104 31 13 195000000000000000 36 (132104*31) 4337454 [
  ⟨6355,2862,6013,53,910,4337454,101453969222164⟩] = true := by decide +kernel
private theorem rise13at31g6 : rapidRows 132104 31 13 195000000000000000 37 (132104*31) 4337454 [
  ⟨6355,2862,6013,53,1002,4337454,101434287224017⟩] = true := by decide +kernel
private theorem rise13at31g7 : rapidRows 132104 31 13 195000000000000000 38 (132104*31) 4337454 [
  ⟨6355,2862,5977,53,1093,4216587,99931173421685⟩,
  ⟨6285,2873,5937,52,1034,4337454,100036770270029⟩] = true := by decide +kernel
private theorem rise13at31g8 : rapidRows 132104 31 13 195000000000000000 39 (132104*31) 4337454 [
  ⟨6355,2862,5977,53,1185,4216587,99917518749220⟩,
  ⟨6285,2873,5937,52,1126,4337454,100020935745909⟩] = true := by decide +kernel
private theorem rise13at31g9 : rapidRows 132104 31 13 195000000000000000 40 (132104*31) 4337454 [
  ⟨6355,2862,5977,53,1276,4216587,99907682361976⟩,
  ⟨6285,2873,5937,52,1218,4337454,100007780336509⟩] = true := by decide +kernel
private theorem rise13at31g10 : rapidRows 132104 31 13 195000000000000000 41 (132104*31) 4337454 [
  ⟨6132,2761,5799,51,1162,4337454,87891241165821⟩] = true := by decide +kernel
private theorem rise13at31g11 : rapidRows 132104 31 13 195000000000000000 42 (132104*31) 4337454 [
  ⟨6355,2862,5989,52,1402,4337454,101390405117346⟩] = true := by decide +kernel
private theorem rise13at31g12 : rapidRows 132104 31 13 195000000000000000 43 (132104*31) 4337454 [
  ⟨6355,2862,5989,52,1402,4337454,101422366325417⟩] = true := by decide +kernel
private theorem rise13at31g13 : rapidRows 132104 31 13 195000000000000000 44 (132104*31) 4337454 [
  ⟨6355,2862,5989,52,1402,4337454,101454424239110⟩] = true := by decide +kernel

theorem rise13at31 : Contact.RidgeGrid 132104 31 13 195000000000000000 := by
  refine split_ridge (l:=4337454) (by decide +kernel) ?_ (ts:=[
  ⟨5945,2735,5610,49,4344779,81177165057839⟩,
  ⟨5945,2735,5613,49,4359430,81284587154312⟩,
  ⟨5945,2735,5620,49,4388731,81535500437592⟩,
  ⟨6257,2878,5914,51,4447333,100601821419687⟩,
  ⟨6257,2878,5944,51,4564537,101863269901374⟩,
  ⟨6257,2878,5978,51,4681742,103306675732863⟩,
  ⟨5878,2939,5674,49,4798946,96830367309724⟩,
  ⟨5878,2939,5732,49,5033354,99293158442578⟩,
  ⟨5878,2939,5765,48,5267763,101914266219568⟩,
  ⟨5388,3017,5369,45,5502171,93509634165341⟩,
  ⟨5388,3017,5440,44,5970988,97958386759417⟩,
  ⟨4910,3093,5141,40,6908622,94740062380368⟩,
  ⟨4537,3153,4851,35,7846256,92847573681928⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise13at31g0 hj hj'
  · exact rapidRows_sound rise13at31g1 hj hj'
  · exact rapidRows_sound rise13at31g2 hj hj'
  · exact rapidRows_sound rise13at31g3 hj hj'
  · exact rapidRows_sound rise13at31g4 hj hj'
  · exact rapidRows_sound rise13at31g5 hj hj'
  · exact rapidRows_sound rise13at31g6 hj hj'
  · exact rapidRows_sound rise13at31g7 hj hj'
  · exact rapidRows_sound rise13at31g8 hj hj'
  · exact rapidRows_sound rise13at31g9 hj hj'
  · exact rapidRows_sound rise13at31g10 hj hj'
  · exact rapidRows_sound rise13at31g11 hj hj'
  · exact rapidRows_sound rise13at31g12 hj hj'
  · exact rapidRows_sound rise13at31g13 hj hj'
end Aster71.Biv
end
end UnitMapleRidge0

section UnitMapleRidge1
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Biv
private theorem rise14at25g0 : rapidRows 132104 25 14 180000000000000000 25 (132104*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110163479408951⟩,
  ⟨7060,2791,6292,55,1033,3391260,110428386728177⟩,
  ⟨7032,2798,6285,55,1035,3435390,110648622824406⟩,
  ⟨7004,2804,6258,54,1037,3479520,110764241983802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111028555445302⟩,
  ⟨6951,2818,6246,54,1043,3567780,111291852561030⟩,
  ⟨6922,2823,6238,54,1045,3611910,111311020849052⟩,
  ⟨6898,2831,6234,54,1047,3656040,111737464626287⟩] = true := by decide +kernel
private theorem rise14at25g1 : rapidRows 132104 25 14 180000000000000000 26 (132104*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110174214198924⟩,
  ⟨7060,2791,6292,55,1033,3391260,110438699561177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110671830899267⟩,
  ⟨7004,2804,6258,54,1037,3479520,110774596233802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111039589487750⟩,
  ⟨6951,2818,6246,54,1043,3567780,111303553801870⟩,
  ⟨6922,2823,6238,54,1045,3611910,111323364967498⟩,
  ⟨6898,2831,6234,54,1047,3656040,111750505171651⟩] = true := by decide +kernel
private theorem rise14at25g2 : rapidRows 132104 25 14 180000000000000000 27 (132104*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110185075246044⟩,
  ⟨7060,2791,6292,55,1033,3391260,110449012394177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110681656357715⟩,
  ⟨7004,2804,6258,54,1037,3479520,110784992025552⟩,
  ⟨6977,2811,6252,54,1040,3523650,111050623530198⟩,
  ⟨6951,2818,6246,54,1043,3567780,111315255042710⟩,
  ⟨6922,2823,6238,54,1045,3611910,111335710422389⟩,
  ⟨6898,2831,6234,54,1047,3656040,111763548668579⟩] = true := by decide +kernel
private theorem rise14at25g3 : rapidRows 132104 25 14 180000000000000000 28 (132104*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110195936293164⟩,
  ⟨7060,2791,6292,55,1033,3391260,110459366644177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110691481816163⟩,
  ⟨7004,2804,6258,54,1037,3479520,110795387817302⟩,
  ⟨6977,2811,6252,54,1040,3523650,111061701142536⟩,
  ⟨6951,2818,6246,54,1043,3567780,111327001813670⟩,
  ⟨6922,2823,6238,54,1045,3611910,111348103278942⟩,
  ⟨6898,2831,6234,54,1047,3656040,111776641587628⟩] = true := by decide +kernel
private theorem rise14at25g4 : rapidRows 132104 25 14 180000000000000000 29 (132104*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110206840397089⟩,
  ⟨7060,2791,6273,54,1033,3391260,110474504921427⟩,
  ⟨7032,2798,6266,54,1035,3435390,110701347215499⟩,
  ⟨7004,2804,6258,54,1037,3479520,110805825275552⟩,
  ⟨6977,2811,6252,54,1040,3523650,111072778754874⟩,
  ⟨6951,2818,6246,54,1043,3567780,111338748584630⟩,
  ⟨6922,2823,6238,54,1045,3611910,111360497208791⟩,
  ⟨6898,2831,6234,54,1047,3656040,111789737469648⟩] = true := by decide +kernel
private theorem rise14at25g5 : rapidRows 132104 25 14 180000000000000000 30 (132104*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110212050922083⟩,
  ⟨7060,2791,6273,54,1033,3391260,110483783842002⟩,
  ⟨7032,2798,6266,54,1035,3435390,110711212614835⟩,
  ⟨7004,2804,6258,54,1037,3479520,110816262733802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111083900065880⟩,
  ⟨6951,2818,6246,54,1043,3567780,111350541018580⟩,
  ⟨6922,2823,6238,54,1045,3611910,111372938678867⟩,
  ⟨6898,2831,6234,54,1047,3656040,111802882919628⟩] = true := by decide +kernel
private theorem rise14at25g6 : rapidRows 132104 25 14 180000000000000000 31 (132104*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110221836560921⟩,
  ⟨7060,2791,6273,54,1033,3391260,110493101026167⟩,
  ⟨7032,2798,6266,54,1035,3435390,110721118076830⟩,
  ⟨7004,2804,6258,54,1037,3479520,110826741983802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111095021376886⟩,
  ⟨6951,2818,6246,54,1043,3567780,111362333452530⟩,
  ⟨6922,2823,6238,54,1045,3611910,111385381226387⟩,
  ⟨6898,2831,6234,54,1047,3656040,111816031073608⟩] = true := by decide +kernel
private theorem rise14at25g7 : rapidRows 132104 25 14 180000000000000000 32 (132104*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110231622199759⟩,
  ⟨7060,2791,6273,54,1033,3391260,110502418210332⟩,
  ⟨7032,2798,6266,54,1035,3435390,110731023538825⟩,
  ⟨7004,2804,6258,54,1037,3479520,110837221233802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111106186515846⟩,
  ⟨6951,2818,6246,54,1043,3567780,111374171682340⟩,
  ⟨6922,2823,6238,54,1045,3611910,111397871452707⟩,
  ⟨6898,2831,6234,54,1047,3656040,111829228941408⟩] = true := by decide +kernel
private theorem rise14at25g8 : rapidRows 132104 25 14 180000000000000000 33 (132104*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110241447658207⟩,
  ⟨7060,2791,6273,54,1033,3391260,110511773776428⟩,
  ⟨7032,2798,6266,54,1035,3435390,110740969185250⟩,
  ⟨7004,2804,6258,54,1037,3479520,110847742400802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111117351654806⟩,
  ⟨6951,2818,6246,54,1043,3567780,111386009912150⟩,
  ⟨6922,2823,6238,54,1045,3611910,111410362490227⟩,
  ⟨6898,2831,6234,54,1047,3656040,111842429523618⟩] = true := by decide +kernel
private theorem rise14at25g9 : rapidRows 132104 25 14 180000000000000000 34 (132104*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110251273116655⟩,
  ⟨7060,2791,6273,54,1033,3391260,110521866644177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110750914831675⟩,
  ⟨7004,2804,6258,54,1037,3479520,110858263567802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111128560751006⟩,
  ⟨6951,2818,6246,54,1043,3567780,111397894071206⟩,
  ⟨6922,2823,6238,54,1045,3611910,111422901345127⟩,
  ⟨6898,2831,6234,54,1047,3656040,111855679965528⟩] = true := by decide +kernel
private theorem rise14at25g10 : rapidRows 132104 25 14 180000000000000000 35 (132104*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110261138515991⟩,
  ⟨7060,2791,6273,54,1033,3391260,110532345894177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110760900784795⟩,
  ⟨7004,2804,6258,54,1037,3479520,110868826777553⟩,
  ⟨6977,2811,6252,54,1040,3523650,111139769847206⟩,
  ⟨6951,2818,6246,54,1043,3567780,111409778230262⟩,
  ⟨6922,2823,6238,54,1045,3611910,111435441014350⟩,
  ⟨6898,2831,6234,54,1047,3656040,111868932859794⟩] = true := by decide +kernel
private theorem rise14at25g11 : rapidRows 132104 25 14 180000000000000000 36 (132104*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110271003915327⟩,
  ⟨7060,2791,6273,54,1033,3391260,110542867061177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110770886737915⟩,
  ⟨7004,2804,6258,54,1037,3479520,110879389987304⟩,
  ⟨6977,2811,6252,54,1040,3523650,111151023030441⟩,
  ⟨6951,2818,6246,54,1043,3567780,111421708451950⟩,
  ⟨6922,2823,6238,54,1045,3611910,111448028639539⟩,
  ⟨6898,2831,6234,54,1047,3656040,111882235759659⟩] = true := by decide +kernel
private theorem rise14at25g12 : rapidRows 132104 25 14 180000000000000000 37 (132104*25) 3656040 [
  ⟨7337,2780,6483,55,1362,3347130,118057183094698⟩,
  ⟨7307,2786,6456,54,1365,3391260,118193774151668⟩,
  ⟨7278,2794,6448,54,1369,3435390,118486969555728⟩,
  ⟨7249,2801,6440,54,1372,3479520,118695659135253⟩,
  ⟨7220,2808,6432,54,1376,3523650,118902122862879⟩,
  ⟨7192,2815,6425,54,1368,3567780,119156761166428⟩,
  ⟨7164,2822,6418,54,1188,3611910,119467708396239⟩,
  ⟨7136,2829,6411,54,1168,3656040,119724792143775⟩] = true := by decide +kernel
private theorem rise14at25g13 : rapidRows 132104 25 14 180000000000000000 38 (132104*25) 3656040 [
  ⟨7337,2780,6478,54,1362,3391260,118706001595078⟩,
  ⟨7278,2794,6461,54,1369,3479520,119088988871367⟩,
  ⟨7220,2808,6446,54,1376,3567780,119554933738195⟩,
  ⟨7164,2822,6431,54,1383,3656040,120014517206150⟩] = true := by decide +kernel
private theorem rise14at25g14 : rapidRows 132104 25 14 180000000000000000 39 (132104*25) 3656040 [
  ⟨7337,2780,6505,54,1362,3479520,119935482696487⟩,
  ⟨7220,2808,6446,54,1376,3567780,119573957607115⟩,
  ⟨7164,2822,6431,54,1383,3656040,120035652913366⟩] = true := by decide +kernel

theorem rise14at25 : Contact.RidgeGrid 132104 25 14 180000000000000000 := by
  refine split_ridge (l:=3656040) (by decide +kernel) ?_ (ts:=[
  ⟨5988,2515,5414,47,3659606,66479618276582⟩,
  ⟨5988,2515,5415,47,3666738,66509903898110⟩,
  ⟨5988,2515,5417,47,3673870,66570495513836⟩,
  ⟨5988,2515,5420,47,3688134,66661433851203⟩,
  ⟨6538,2746,5915,51,3702398,94942310807728⟩,
  ⟨6538,2746,5921,51,3730926,95179552157420⟩,
  ⟨6538,2746,5929,51,3759454,95496326270444⟩,
  ⟨6538,2746,5938,51,3787983,95853314262394⟩,
  ⟨6538,2746,5946,51,3816511,96171184711538⟩,
  ⟨6538,2746,5960,51,3873568,96728696435125⟩,
  ⟨5988,2515,5456,46,3930625,68420737934440⟩,
  ⟨6680,2939,6142,53,3987682,117158911781230⟩,
  ⟨6680,2939,6159,53,4044739,117960485243807⟩,
  ⟨6680,2939,6176,53,4101796,118765318070545⟩,
  ⟨4743,2087,4389,37,4215909,30427835913145⟩,
  ⟨6490,2985,6073,52,4330023,118561492438889⟩,
  ⟨6490,2985,6079,51,4444137,120038022650346⟩,
  ⟨6490,2985,6112,51,4558251,121646291903266⟩,
  ⟨6490,2985,6117,50,4672364,123163125360074⟩,
  ⟨6141,3070,5915,50,4900591,119793190427911⟩,
  ⟨6141,3070,5949,49,5128818,122872309898278⟩,
  ⟨5681,3181,5609,47,5357046,116527930224609⟩,
  ⟨5681,3181,5637,46,5585273,119500257124350⟩,
  ⟨5226,3292,5336,44,6041727,114166357804750⟩,
  ⟨5226,3292,5373,42,6498182,119636135057826⟩,
  ⟨4864,3380,5096,39,6954636,115390381316476⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at25g0 hj hj'
  · exact rapidRows_sound rise14at25g1 hj hj'
  · exact rapidRows_sound rise14at25g2 hj hj'
  · exact rapidRows_sound rise14at25g3 hj hj'
  · exact rapidRows_sound rise14at25g4 hj hj'
  · exact rapidRows_sound rise14at25g5 hj hj'
  · exact rapidRows_sound rise14at25g6 hj hj'
  · exact rapidRows_sound rise14at25g7 hj hj'
  · exact rapidRows_sound rise14at25g8 hj hj'
  · exact rapidRows_sound rise14at25g9 hj hj'
  · exact rapidRows_sound rise14at25g10 hj hj'
  · exact rapidRows_sound rise14at25g11 hj hj'
  · exact rapidRows_sound rise14at25g12 hj hj'
  · exact rapidRows_sound rise14at25g13 hj hj'
  · exact rapidRows_sound rise14at25g14 hj hj'
private theorem rise13at30g0 : rapidRows 132104 30 13 195000000000000000 30 (132104*30) 4281941 [
  ⟨6494,2918,6061,55,1080,4003392,105489372295938⟩,
  ⟨6470,2921,6056,55,1081,4043185,105479526459375⟩,
  ⟨6446,2925,6027,54,1082,4082978,105495842433239⟩,
  ⟨6422,2929,6022,54,1084,4122770,105557174794759⟩,
  ⟨6400,2933,6018,54,1085,4162563,105662601907826⟩,
  ⟨6539,2959,6133,54,574,4202356,113041851341792⟩,
  ⟨6515,2963,6140,54,575,4281941,113664694999647⟩] = true := by decide +kernel
private theorem rise13at30g1 : rapidRows 132104 30 13 195000000000000000 31 (132104*30) 4281941 [
  ⟨6494,2918,6061,55,1080,4003392,105508199981163⟩,
  ⟨6470,2921,6056,55,1081,4043185,105498930935055⟩,
  ⟨6611,2947,6173,55,676,4082978,112854337588334⟩,
  ⟨6587,2951,6168,55,656,4122770,112937735510353⟩,
  ⟨6563,2955,6162,55,636,4162563,112975052202784⟩,
  ⟨6539,2959,6133,54,615,4202356,113034984605955⟩,
  ⟨6515,2963,6140,54,594,4281941,113663576118810⟩] = true := by decide +kernel
private theorem rise13at30g2 : rapidRows 132104 30 13 195000000000000000 32 (132104*30) 4281941 [
  ⟨6661,2939,6220,56,811,4043185,113310405718408⟩,
  ⟨6611,2947,6185,55,771,4122770,113370976814420⟩,
  ⟨6563,2955,6175,55,730,4202356,113539594189800⟩,
  ⟨6515,2963,6140,54,689,4281941,113641074403284⟩] = true := by decide +kernel
private theorem rise13at30g3 : rapidRows 132104 30 13 195000000000000000 33 (132104*30) 4281941 [
  ⟨6661,2939,6220,56,905,4043185,113283669594138⟩,
  ⟨6611,2947,6185,55,865,4122770,113344846791268⟩,
  ⟨6563,2955,6175,55,825,4202356,113513430237696⟩,
  ⟨6515,2963,6140,54,624,4281941,113664794327167⟩] = true := by decide +kernel
private theorem rise13at30g4 : rapidRows 132104 30 13 195000000000000000 34 (132104*30) 4281941 [
  ⟨6661,2939,6220,56,999,4043185,113257364093029⟩,
  ⟨6611,2947,6185,55,800,4122770,113378015312822⟩,
  ⟨6563,2955,6175,55,760,4202356,113545259995752⟩,
  ⟨6515,2963,6140,54,719,4281941,113645190413927⟩] = true := by decide +kernel
private theorem rise13at30g5 : rapidRows 132104 30 13 195000000000000000 35 (132104*30) 4281941 [
  ⟨6661,2939,6220,56,1093,4043185,113232653813337⟩,
  ⟨6611,2947,6185,55,895,4122770,113356239128982⟩,
  ⟨6563,2955,6175,55,854,4202356,113524034094118⟩,
  ⟨6515,2963,6140,54,814,4281941,113624294697351⟩] = true := by decide +kernel
private theorem rise13at30g6 : rapidRows 132104 30 13 195000000000000000 36 (132104*30) 4281941 [
  ⟨6511,2964,6086,55,1197,4043185,110060156182530⟩,
  ⟨6611,2947,6185,55,989,4122770,113335438064494⟩,
  ⟨6563,2955,6175,55,949,4202356,113502876712692⟩,
  ⟨6515,2963,6140,54,909,4281941,113603128647095⟩] = true := by decide +kernel
private theorem rise13at30g7 : rapidRows 132104 30 13 195000000000000000 37 (132104*30) 4281941 [
  ⟨6661,2939,6185,55,1123,4003392,112697637477228⟩,
  ⟨6636,2943,6179,55,1103,4043185,112736937355728⟩,
  ⟨6611,2947,6185,55,1083,4122770,113316145500171⟩,
  ⟨6563,2955,6175,55,1043,4202356,113483509095527⟩,
  ⟨6515,2963,6140,54,1003,4281941,113583018324549⟩] = true := by decide +kernel
private theorem rise13at30g8 : rapidRows 132104 30 13 195000000000000000 38 (132104*30) 4281941 [
  ⟨6511,2964,6086,55,1227,4043185,110094791502054⟩,
  ⟨6611,2947,6185,55,1177,4122770,113299065198193⟩,
  ⟨6563,2955,6175,55,1138,4202356,113466047502833⟩,
  ⟨6515,2963,6140,54,1098,4281941,113563992057777⟩] = true := by decide +kernel
private theorem rise13at30g9 : rapidRows 132104 30 13 195000000000000000 39 (132104*30) 4281941 [
  ⟨6511,2964,6111,55,1322,4122770,111198022553066⟩,
  ⟨6563,2955,6175,55,1232,4202356,113451906914917⟩,
  ⟨6515,2963,6140,54,1193,4281941,113546993829289⟩] = true := by decide +kernel
private theorem rise13at30g10 : rapidRows 132104 30 13 195000000000000000 40 (132104*30) 4281941 [
  ⟨6661,2939,6222,55,1405,4122770,114320550103012⟩,
  ⟨6563,2955,6151,54,1327,4202356,113410152456058⟩,
  ⟨6515,2963,6140,54,1288,4281941,113532136258716⟩] = true := by decide +kernel
private theorem rise13at30g11 : rapidRows 132104 30 13 195000000000000000 41 (132104*30) 4281941 [
  ⟨6661,2939,6222,55,1440,4122770,114338330164650⟩,
  ⟨6417,2980,6067,54,1434,4281941,111446741836218⟩] = true := by decide +kernel
private theorem rise13at30g12 : rapidRows 132104 30 13 195000000000000000 42 (132104*30) 4281941 [
  ⟨6511,2964,6137,54,1452,4281941,113464665537823⟩] = true := by decide +kernel
private theorem rise13at30g13 : rapidRows 132104 30 13 195000000000000000 43 (132104*30) 4281941 [
  ⟨6661,2939,6248,54,1440,4281941,116650869826769⟩] = true := by decide +kernel

theorem rise13at30 : Contact.RidgeGrid 132104 30 13 195000000000000000 := by
  refine split_ridge (l:=4281941) (by decide +kernel) ?_ (ts:=[
  ⟨6343,2791,5938,51,4289176,95413693292881⟩,
  ⟨6343,2791,5940,51,4296411,95493012589864⟩,
  ⟨6140,2824,5793,51,4310881,91909098083460⟩,
  ⟨6140,2824,5800,51,4339821,92183144397534⟩,
  ⟨6464,2973,6097,53,4368761,113638815710414⟩,
  ⟨6464,2973,6111,53,4426641,114283678335821⟩,
  ⟨6464,2973,6142,53,4542402,115717664619987⟩,
  ⟨6464,2973,6148,52,4658162,117198827297843⟩,
  ⟨6076,3038,5894,51,4889683,111461067845258⟩,
  ⟨6076,3038,5929,50,5121204,114401238249392⟩,
  ⟨5574,3121,5529,47,5352725,105248359777774⟩,
  ⟨5574,3121,5604,46,5815766,110279589541434⟩,
  ⟨5084,3203,5218,42,6278808,102749397393564⟩,
  ⟨5084,3203,5248,40,6741849,107681588020344⟩,
  ⟨4701,3267,5023,37,7667932,105287569387470⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise13at30g0 hj hj'
  · exact rapidRows_sound rise13at30g1 hj hj'
  · exact rapidRows_sound rise13at30g2 hj hj'
  · exact rapidRows_sound rise13at30g3 hj hj'
  · exact rapidRows_sound rise13at30g4 hj hj'
  · exact rapidRows_sound rise13at30g5 hj hj'
  · exact rapidRows_sound rise13at30g6 hj hj'
  · exact rapidRows_sound rise13at30g7 hj hj'
  · exact rapidRows_sound rise13at30g8 hj hj'
  · exact rapidRows_sound rise13at30g9 hj hj'
  · exact rapidRows_sound rise13at30g10 hj hj'
  · exact rapidRows_sound rise13at30g11 hj hj'
  · exact rapidRows_sound rise13at30g12 hj hj'
  · exact rapidRows_sound rise13at30g13 hj hj'
private theorem rise11at32g0 : rapidRows 132104 32 11 180000000000000000 32 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,692,4308467,202616504109560⟩] = true := by decide +kernel
private theorem rise11at32g1 : rapidRows 132104 32 11 180000000000000000 33 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,808,4308467,202571054314682⟩] = true := by decide +kernel
private theorem rise11at32g2 : rapidRows 132104 32 11 180000000000000000 34 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,925,4308467,202521787994863⟩] = true := by decide +kernel
private theorem rise11at32g3 : rapidRows 132104 32 11 180000000000000000 35 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,1041,4308467,202473267549482⟩] = true := by decide +kernel
private theorem rise11at32g4 : rapidRows 132104 32 11 180000000000000000 36 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,1158,4308467,202427988838986⟩] = true := by decide +kernel
private theorem rise11at32g5 : rapidRows 132104 32 11 180000000000000000 37 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,1274,4308467,202391064343833⟩] = true := by decide +kernel
private theorem rise11at32g6 : rapidRows 132104 32 11 180000000000000000 38 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,1391,4308467,202364690753963⟩] = true := by decide +kernel
private theorem rise11at32g7 : rapidRows 132104 32 11 180000000000000000 39 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,1507,4308467,202353491242278⟩] = true := by decide +kernel
private theorem rise11at32g8 : rapidRows 132104 32 11 180000000000000000 40 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,1624,4308467,202358805380791⟩] = true := by decide +kernel
private theorem rise11at32g9 : rapidRows 132104 32 11 180000000000000000 41 (132104*32) 4308467 [
  ⟨7297,3641,7117,70,1740,4308467,202383563668299⟩] = true := by decide +kernel
private theorem rise11at32g10 : rapidRows 132104 32 11 180000000000000000 42 (132104*32) 4308467 [
  ⟨7297,3641,7092,69,1784,4308467,202392747606647⟩] = true := by decide +kernel
private theorem rise11at32g11 : rapidRows 132104 32 11 180000000000000000 43 (132104*32) 4308467 [
  ⟨7297,3641,7092,69,1784,4308467,202497906539207⟩] = true := by decide +kernel

theorem rise11at32 : Contact.RidgeGrid 132104 32 11 180000000000000000 := by
  refine split_ridge (l:=4308467) (by decide +kernel) ?_ (ts:=[
  ⟨6096,2926,5913,57,4335342,91057593658684⟩,
  ⟨6096,3048,5967,58,4442845,100444599968357⟩,
  ⟨6096,3048,5974,57,4550348,101785187512878⟩,
  ⟨6096,3048,6009,57,4657851,103264028549395⟩,
  ⟨5410,2921,5372,51,4765354,76302505742801⟩,
  ⟨5410,2921,5373,50,4872857,77296636867200⟩,
  ⟨5997,3478,6035,57,4980360,137973235136178⟩,
  ⟨5997,3478,6040,56,5087863,139858065157158⟩,
  ⟨4198,2435,4245,39,5195366,33948096271896⟩,
  ⟨3523,2043,3559,32,5302869,17008916677073⟩,
  ⟨4478,2821,4558,41,5410372,53834648888608⟩,
  ⟨3918,2468,4014,36,5517875,31936279276561⟩,
  ⟨4967,3129,5097,45,5625378,83814315997330⟩,
  ⟨3288,2071,3365,29,5732881,16210698479883⟩,
  ⟨3288,2071,3383,29,5840384,16424839019626⟩,
  ⟨3918,2468,4033,34,5947886,33601458552508⟩,
  ⟨4478,2821,4639,39,6055389,58194317232790⟩,
  ⟨3288,2071,3401,28,6162892,17050862302415⟩,
  ⟨5409,4598,5823,51,6377898,246262482320467⟩,
  ⟨5409,4598,5893,50,6807909,256832390705365⟩,
  ⟨5409,4598,5936,46,7667932,277680493473759⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise11at32g0 hj hj'
  · exact rapidRows_sound rise11at32g1 hj hj'
  · exact rapidRows_sound rise11at32g2 hj hj'
  · exact rapidRows_sound rise11at32g3 hj hj'
  · exact rapidRows_sound rise11at32g4 hj hj'
  · exact rapidRows_sound rise11at32g5 hj hj'
  · exact rapidRows_sound rise11at32g6 hj hj'
  · exact rapidRows_sound rise11at32g7 hj hj'
  · exact rapidRows_sound rise11at32g8 hj hj'
  · exact rapidRows_sound rise11at32g9 hj hj'
  · exact rapidRows_sound rise11at32g10 hj hj'
  · exact rapidRows_sound rise11at32g11 hj hj'
end Aster71.Biv
end
end UnitMapleRidge1
