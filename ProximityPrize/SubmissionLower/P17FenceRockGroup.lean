import ProximityPrize.SubmissionLower.P17ShoreGridGroup
import ProximityPrize.SubmissionLower.P17SpectrumTapGroup

section PartP16FenceRock
set_option linter.all false
set_option Elab.async false

section UnitUplandFold
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Pine71.Biv
open Pine71.Bevel Pine71.Bevel.Flat Finset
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
  decide ((d≤178305 ∧ e*(l+178305-d)+l≤m*178305) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178304)/178305
    Contact.Tight d b u n a w t ∧ Contact.limitAt d i m e ≤ t*178305)) &&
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

end Pine71.Biv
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
namespace Pine71.Biv
open Pine71.Bevel Pine71.Bevel.Flat Finset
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
  decide ((d≤178305 ∧ e*(l+178305-d)+l≤m*178305) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178304)/178305
    Contact.Tight d b u n a w t ∧ Contact.limitAt d i m e ≤ t*178305)) &&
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

end Pine71.Biv
end
end
end UnitUplandRapid


namespace Pine71.Biv
open Bevel
variable {d b u p n i j r L R : ℕ}

def firstSteps (d b u n j : ℕ) : ℕ → List Step → Bool
  | i,[] => decide (j ≤ i)
  | i,x::xs => x.tight_passes d b u n i && firstSteps d b u n j (x.high+1) xs

theorem firstSteps_sound {xs : List Step} (h : firstSteps d b u n j i xs=true)
    (hi : i≤L) (hl : L<j) : tight_usable d b u n L := by
  induction xs generalizing i with
  | nil => rw [firstSteps,decide_eq_true_eq] at h;omega
  | cons x xs ih =>
    rw [firstSteps,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.tight_sound h.1 hi hx
    exact ih h.2 (by omega)

def manySlopes (d b u n i j : ℕ) : ℕ → List (List SlopeStep) → Bool
  | r,[] => decide (b+u<r)
  | r,x::xs => rapidRows d b u n r i j x && manySlopes d b u n i j (r+1) xs

theorem manySlopes_sound {xs : List (List SlopeStep)} (h : manySlopes d b u n i j r xs=true)
    (hi : i≤L) (hj : L≤j) (hl : r≤R) (hu : R≤b+u) :
    Contact.RidgeSupply d b u n R L := by
  induction xs generalizing r with
  | nil => rw [manySlopes,decide_eq_true_eq] at h;omega
  | cons x xs ih =>
    rw [manySlopes,Bool.and_eq_true] at h
    by_cases hx : R=r
    · subst R; exact rapidRows_sound h.1 hi hj
    exact ih h.2 (by omega)

theorem rocks {xs ys : List Step} {zs : List (List SlopeStep)}
    (hb : Tests.Below b u (295+b) (128+u) n)
    (h₁ : firstSteps d b u n i (d*b) xs=true)
    (h₂ : manySlopes d b u n i j b zs=true)
    (h₃ : tight_schedule d b u n (j+1) ys=true) :
    Contact.RidgeGrid d b u n := by
  refine ⟨hb,?_⟩
  intro L hl hu R hr hr'
  by_cases hx : L < i
  · exact Or.inr (firstSteps_sound h₁ hl hx)
  by_cases hy : L≤j
  · exact Or.inl (manySlopes_sound h₂ (le_of_not_gt hx) hy hr hr')
  exact Or.inr (tight_schedule_sound h₃ (by omega) hu)
end Pine71.Biv
end PartP16FenceRock

section PartP16FenceSummit
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

theorem Summit.plain {x : Window}
    (ht : x.lo=b ∧ x.hi=b ∧ 0<n ∧ startWindowI x u 0 0 0 n (117820^2)) : Summit b u n := by
  intro k _ E _ _ _ _ _ _ f ρ R H src hb hu h _
  subst b u
  obtain ⟨g⟩ := src.table
  obtain ⟨hl,hr,hn,hw⟩ := ht
  have hd := Reserve.one (W:=focusOnly) f (fieldJet E ρ f) R rfl rfl
  have ha := src.seed.regular H h.toAtom h.full.derivative
  exact h.large.not_ge (h.full.price_start (tiny_supply ρ f (fun {_} hz => src.fits _ hz))
    (early_supply Biv.launch_surplus ρ f (fun {_} hz => src.fits _ hz))
    g hd.prior (by intro z hz;simp) ha (h.toAtom.box src.seed) (by decide)
    hn (Or.inl (hw.sound h.full.low hl.le hr.ge)) h.full.low).le

theorem Summit.ridge (gc : RidgeGrid 132140 b u p) : Summit b u p := by
  intro k _ E _ _ _ _ _ _ f ρ R H src hb hu h _
  subst b u
  exact ridge_reject src h gc le_rfl src.fits


end Pine71.Credits
end
end PartP16FenceSummit

section PartP16FenceIce0
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem frost11at35 : Summit 35 11 65000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2772,1385,2722,25,4778101,4434279059866⟩,⟨2525,1387,2512,23,5040813,3830310546397⟩,⟨2379,1427,2392,21,5504814,3814811552479⟩,⟨2222,1443,2283,19,6247112,3710375668021⟩,⟨2085,1458,2213,17,7424676,3777427336779⟩,⟨2085,1458,2228,16,8144875,4011990434463⟩,⟨1963,1471,2114,14,8202030,3938734162260⟩]) (by decide +kernel))
theorem frost11at36 : Summit 36 11 65000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2654,1350,2622,24,4892421,3921969372274⟩,⟨2454,1370,2449,22,5209461,3601336867350⟩,⟨2310,1385,2339,20,5796842,3492587534772⟩,⟨2157,1401,2242,18,6707631,3449750715101⟩,⟨2023,1415,2150,15,8321185,3601094945824⟩,⟨1904,1427,2085,14,8380335,3549360880968⟩]) (by decide +kernel))
theorem frost11at37 : Summit 37 11 65000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2580,1312,2562,23,5087271,3575793216201⟩,⟨2304,1340,2310,20,5533414,3154428142807⟩,⟨2121,1358,2178,18,6278047,3000085068354⟩,⟨1965,1374,2093,16,7511808,3010250781222⟩,⟨1965,1374,2103,15,8229214,3189717859186⟩,⟨1849,1386,2035,14,8558640,3128566917941⟩]) (by decide +kernel))
theorem frost12at35 : Summit 35 12 210000000000000000 :=
  Summit.ridge (Biv.rocks (i:=4624900) (j:=4704899)
    (xs:=[]) (ys:=[⟨6413,3089,6229,55,4767680,122877113259745⟩,⟨6136,3121,6028,53,4996463,118259168117183⟩,⟨6251,3325,6194,54,5193267,143043529411328⟩,⟨5555,3055,5540,47,5476721,98502397202636⟩,⟨5852,3376,5908,49,5828870,139473593125231⟩,⟨5954,3762,6106,49,6323424,190998680077236⟩,⟨5759,3846,6017,46,7005233,201281143719687⟩,⟨5536,3874,5896,42,7929044,206728079027903⟩,⟨5218,3912,5626,39,8380335,197284747943629⟩])
    (zs:=[
    [⟨6853,3415,6670,60,1327,4682817,170320296269619⟩,⟨6854,3415,6679,60,1257,4704899,170968921976618⟩],
    [⟨6853,3415,6670,60,1327,4682817,170368547991291⟩,⟨6854,3416,6679,60,1327,4704899,171041300834263⟩],
    [⟨6879,3415,6689,60,1327,4682019,171636502147537⟩,⟨6854,3416,6679,60,1327,4704899,171090068409273⟩],
    [⟨6880,3416,6690,60,1327,4682789,171853934140512⟩,⟨6880,3416,6698,60,1327,4704899,172361671740606⟩],
    [⟨6880,3427,6690,60,1327,4682789,173063387727701⟩,⟨6880,3427,6698,60,1327,4704899,173577016838237⟩],
    [⟨6880,3427,6690,60,1362,4682789,173084920290425⟩,⟨6880,3427,6698,60,1362,4704899,173596111308399⟩],
    [⟨6880,3427,6690,60,1397,4682789,173112244950709⟩,⟨6880,3427,6698,60,1362,4704899,173648396551294⟩],
    [⟨6906,3427,6709,60,1468,4681991,174353435953606⟩,⟨6880,3427,6698,60,1397,4704899,173679209849338⟩],
    [⟨6933,3427,6729,60,1493,4681963,175701625022358⟩,⟨6906,3438,6718,60,1468,4704899,176172831006735⟩],
    [⟨6707,3343,6509,58,1663,4683563,156540293065789⟩,⟨6681,3332,6498,58,1498,4704899,154888048038562⟩],
    [⟨6759,3321,6547,58,1656,4681913,156725631105044⟩,⟨6733,3332,6536,58,1662,4704899,157147684796034⟩],
    [⟨6785,3309,6566,58,1649,4681088,156741463133018⟩,⟨6785,3309,6575,58,1649,4704899,157271480452189⟩],
    [⟨6933,3357,6703,59,1672,4683526,168462363131969⟩,⟨6933,3358,6711,59,1673,4704899,169064087687318⟩]]) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
theorem frost12at36 : Summit 36 12 135000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4699,2264,4576,40,4857843,35749149279153⟩,⟨4497,2288,4404,38,5056043,34251845056142⟩,⟨4221,2321,4187,36,5309248,32159062135721⟩,⟨4028,2343,4046,34,5678867,31206323539478⟩,⟨3879,2361,3959,32,6226697,31221205295444⟩,⟨3671,2385,3821,29,7053330,31138043759486⟩,⟨3446,2411,3697,26,8251679,31547222095662⟩,⟨3248,2435,3540,24,8558640,30483208207776⟩]) (by decide +kernel))
theorem frost12at37 : Summit 37 12 65000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2188,1054,2122,18,4955732,1679756038923⟩,⟨2027,1066,1989,17,5164302,1514488817641⟩,⟨1938,1082,1924,16,5584090,1492784350725⟩,⟨1826,1095,1829,15,5856324,1403976903446⟩,⟨1770,1101,1816,14,6767680,1458016378295⟩,⟨1602,1120,1718,12,8436033,1452902204152⟩,⟨1602,1120,1727,11,8736945,1565750305217⟩]) (by decide +kernel))
theorem frost12at38 : Summit 38 12 65000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2067,1032,2024,17,5215272,1477019894102⟩,⟨1811,1043,1807,15,5681687,1227862071319⟩,⟨1775,1064,1799,14,6463246,1324342624793⟩,⟨1659,1077,1725,12,7918742,1354620785323⟩,⟨1556,1088,1657,11,8829467,1324895031928⟩,⟨1466,1098,1602,10,8915250,1321608658466⟩]) (by decide +kernel))
end Pine71.Credits
end PartP16FenceIce0

section PartP16FenceRocky0
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy20at7 : Summit 7 20 43406000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨7,7,1365,1365,11703548173,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy20at8 : Summit 8 20 41448000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨8,8,1365,1365,11505960846,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy19at7 : Summit 7 19 59540000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨7,7,1287,1287,12949888834,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy19at8 : Summit 8 19 55140000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨8,8,1287,1287,12539549881,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy19at9 : Summit 9 19 51309000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨9,9,1221,1221,12228780663,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy19at10 : Summit 10 19 47935000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨10,10,1221,1221,11895083612,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy19at11 : Summit 11 19 44991000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨11,11,1221,1221,11596963002,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy19at12 : Summit 12 19 42402000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨12,12,1221,1221,11329239284,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy19at13 : Summit 13 19 40113000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨13,13,1221,1221,11088223069,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy19at14 : Summit 14 19 37982000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨14,14,1089,1089,11003597106,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy18at6 : Summit 6 18 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2539,933,2005,17,1477782,1483223428100⟩,⟨2565,920,2069,16,2054160,1583405004898⟩,⟨2527,941,2065,16,2307551,1639005852978⟩,⟨2527,941,2089,16,2548176,1686577502167⟩,⟨2502,955,2093,16,2781872,1739328209922⟩,⟨2455,981,2081,16,3024040,1799148329206⟩,⟨2455,981,2104,16,3251743,1848580010742⟩,⟨2455,981,2126,16,3446355,1896520350762⟩,⟨2455,981,2125,15,3748731,1936367714592⟩,⟨2455,981,2152,15,4050921,1997365045461⟩,⟨2455,981,2179,15,4279320,2059297869423⟩]) (by decide +kernel))

theorem snowy18at7 : Summit 7 18 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2558,895,2028,16,1674717,1437365743564⟩,⟨2495,929,2039,16,2273513,1552621063438⟩,⟨2483,935,2052,16,2492293,1595011892341⟩,⟨2422,968,2028,16,2713076,1646959224902⟩,⟨2422,968,2049,16,2928333,1689494926079⟩,⟨2422,968,2070,16,3127486,1732558074124⟩,⟨2470,942,2106,15,3390959,1755089311462⟩,⟨2422,968,2094,15,3666685,1820317698124⟩,⟨2422,968,2119,15,3936361,1874164851232⟩,⟨2422,968,2143,15,4164206,1926633669920⟩,⟨2300,1034,2073,15,4457625,2010277462831⟩]) (by decide +kernel))

theorem snowy18at8 : Summit 8 18 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2502,897,1991,16,1717924,1377987833944⟩,⟨2452,923,2008,16,2268109,1477558740121⟩,⟨2527,883,2071,15,2500575,1497742053489⟩,⟨2390,956,2004,16,2695497,1563149014081⟩,⟨2390,956,2023,16,2879182,1600091482230⟩,⟨2462,918,2077,15,3115326,1617318228099⟩,⟨2390,956,2045,15,3369214,1676811672595⟩,⟨2390,956,2068,15,3626493,1723632777566⟩,⟨2390,956,2091,15,3860329,1771109594988⟩,⟨2323,991,2062,15,4124083,1829679055563⟩,⟨2267,1020,2045,15,4411953,1892137403418⟩,⟨2267,1020,2070,15,4635930,1949268969152⟩]) (by decide +kernel))

theorem snowy18at9 : Summit 9 18 135000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3487,1282,2800,23,1819266,5538186073052⟩,⟨3487,1282,2850,22,2296811,5842706707877⟩,⟨3432,1310,2873,22,2782038,6192416606252⟩,⟨3363,1345,2847,22,2972809,6348117438115⟩,⟨3363,1345,2871,22,3156369,6481336721843⟩,⟨3363,1345,2895,22,3330764,6615900244467⟩,⟨3363,1345,2899,21,3551664,6744362055385⟩,⟨3363,1345,2926,21,3774322,6900047504887⟩,⟨3363,1345,2953,21,3983251,7057625540022⟩,⟨3298,1378,2931,21,4213218,7250561945498⟩,⟨3188,1434,2878,21,4459074,7472475342374⟩,⟨3188,1434,2908,21,4709904,7664935639859⟩,⟨3188,1434,2912,20,4814235,7862620815824⟩]) (by decide +kernel))

theorem snowy18at10 : Summit 10 18 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2467,863,1987,15,2069290,1298736772054⟩,⟨2403,895,1990,15,2631577,1389541416949⟩,⟨2378,907,1991,15,2846441,1424713531312⟩,⟨2330,931,1975,15,3062656,1463944105255⟩,⟨2330,931,1995,15,3278436,1500840572730⟩,⟨2330,931,2014,15,3466392,1536304703806⟩,⟨2226,889,1934,14,3690570,1303614088749⟩,⟨2330,931,2030,14,3973177,1604759572111⟩,⟨2330,931,2054,14,4257188,1651765784364⟩,⟨2330,931,2078,14,4510790,1699397248205⟩,⟨2206,992,2007,14,4856001,1761480531345⟩,⟨2206,992,2036,14,4992540,1824385405251⟩]) (by decide +kernel))

theorem snowy18at11 : Summit 11 18 76067000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨11,11,1147,1147,14216018151,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy18at12 : Summit 12 18 67269000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨12,12,1147,1147,13454817488,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy18at13 : Summit 13 18 60292000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨13,13,1147,1147,12819669337,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy18at14 : Summit 14 18 54480000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨14,14,1023,1023,12440710401,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy18at15 : Summit 15 18 49645000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨15,15,1023,1023,11956648564,1,1⟩,rfl,rfl,by decide +kernel⟩

end Pine71.Credits
end PartP16FenceRocky0

section PartP16FenceRocky1
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy18at16 : Summit 16 18 45606000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨16,16,1023,1023,11537476297,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy18at17 : Summit 17 18 42188000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨17,17,1023,1023,11171348973,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy18at18 : Summit 18 18 39263000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨18,18,1023,1023,10849195463,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy18at19 : Summit 19 18 36735000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨19,19,1023,1023,10563891463,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy17at6 : Summit 6 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2939,1080,2319,21,1344270,2513302927478⟩,⟨3065,1127,2472,21,1838706,3168057568316⟩,⟨3036,1143,2509,21,2293186,3367765484788⟩,⟨2991,1168,2497,21,2467499,3456093883101⟩,⟨2962,1184,2497,21,2635925,3540088135672⟩,⟨2962,1184,2518,21,2794570,3614161745410⟩,⟨2962,1184,2521,20,2988769,3680934431051⟩,⟨2962,1184,2544,20,3189920,3764339511425⟩,⟨2962,1184,2568,20,3386241,3852436126784⟩,⟨2962,1184,2591,20,3560809,3937754970393⟩,⟨2962,1184,2591,19,3794395,4012303286529⟩,⟨2814,1265,2530,20,4014515,4198528076515⟩,⟨2814,1265,2555,20,4101015,4300800005595⟩]) (by decide +kernel))

theorem snowy17at7 : Summit 7 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3055,1096,2421,21,1486885,2868678806898⟩,⟨2995,1128,2435,21,1946900,3055135911488⟩,⟨3055,1096,2490,20,2144156,3105779030649⟩,⟨3008,1121,2478,20,2337887,3193592045747⟩,⟨3008,1121,2501,20,2529151,3267343299373⟩,⟨2978,1137,2501,20,2716624,3351194452208⟩,⟨2920,1168,2480,20,2899667,3445710146962⟩,⟨2920,1168,2502,20,3086381,3521633800895⟩,⟨2920,1168,2524,20,3260321,3598489364123⟩,⟨2920,1168,2544,20,3405749,3669037236318⟩,⟨2920,1168,2542,19,3627175,3728562054959⟩,⟨2920,1168,2567,19,3847236,3819334062537⟩,⟨2772,1247,2504,20,4029488,3979130100394⟩,⟨2772,1247,2503,19,4279320,4063950666427⟩]) (by decide +kernel))

theorem snowy17at8 : Summit 8 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2873,1056,2301,20,1673111,2392892822340⟩,⟨2968,1107,2430,20,2178909,2974725441391⟩,⟨2938,1122,2462,20,2626427,3146539327379⟩,⟨2880,1152,2439,20,2794456,3222953515521⟩,⟨2880,1152,2459,20,2959723,3288602363661⟩,⟨2880,1152,2479,20,3113345,3355013544744⟩,⟨2880,1152,2479,19,3313327,3413604347617⟩,⟨2880,1152,2501,19,3516329,3488612809420⟩,⟨2880,1152,2524,19,3713376,3567991109307⟩,⟨2880,1152,2546,19,3885358,3644775070414⟩,⟨2733,1228,2457,19,4110733,3765880795517⟩,⟨2733,1228,2482,19,4350285,3860402867929⟩,⟨2733,1228,2509,19,4457625,3963871629386⟩]) (by decide +kernel))

theorem snowy17at9 : Summit 9 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2978,1068,2396,20,1826497,2698633193759⟩,⟨2917,1098,2404,20,2267244,2854329699885⟩,⟨2917,1098,2424,20,2422253,2913526741145⟩,⟨2843,1136,2387,20,2576323,2978082149036⟩,⟨2843,1136,2405,20,2725762,3033991307580⟩,⟨2843,1136,2423,20,2867290,3090412681787⟩,⟨2900,1106,2466,19,3056151,3123470682310⟩,⟨2843,1136,2444,19,3240969,3209515325223⟩,⟨2843,1136,2465,19,3426316,3277826091769⟩,⟨2843,1136,2486,19,3598866,3346866670996⟩,⟨2843,1136,2505,19,3737243,3410037245634⟩,⟨2843,1136,2500,18,3968546,3462598979779⟩,⟨2693,1211,2436,19,4174411,3586317981459⟩,⟨2693,1211,2459,19,4377856,3669674830908⟩,⟨2693,1211,2457,18,4635930,3751987250672⟩]) (by decide +kernel))

theorem snowy17at10 : Summit 10 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2909,1069,2347,20,1838769,2567093502323⟩,⟨2941,1054,2410,19,2287504,2705492184767⟩,⟨2893,1078,2424,19,2722064,2856957195359⟩,⟨2862,1092,2420,19,2891078,2912276977526⟩,⟨2805,1121,2397,19,3063327,2983604099351⟩,⟨2805,1121,2416,19,3229799,3042275729780⟩,⟨2805,1121,2435,19,3386237,3101497621227⟩,⟨2805,1121,2453,19,3520811,3158143200989⟩,⟨2805,1121,2448,18,3732364,3204214294688⟩,⟨2805,1121,2470,18,3941903,3275360777264⟩,⟨2805,1121,2493,18,4141971,3350664559010⟩,⟨2655,1194,2403,18,4390771,3452856576441⟩,⟨2655,1194,2429,18,4654281,3545133643635⟩,⟨2655,1194,2457,18,4814235,3645667300352⟩]) (by decide +kernel))

theorem snowy17at11 : Summit 11 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2871,1030,2336,19,2082013,2404753374518⟩,⟨2857,1064,2373,19,2504353,2647382355595⟩,⟨2826,1078,2368,19,2662834,2695721956703⟩,⟨2797,1092,2365,19,2824352,2750342287511⟩,⟨2768,1106,2361,19,2975981,2802712829110⟩,⟨2768,1106,2378,19,3119073,2852798013396⟩,⟨2768,1106,2394,19,3245006,2900331201988⟩,⟨2768,1106,2390,18,3427773,2943012274200⟩,⟨2768,1106,2410,18,3625308,3003984697590⟩,⟨2768,1106,2431,18,3819420,3068644827445⟩,⟨2768,1106,2451,18,3986624,3130998390074⟩,⟨2618,1177,2358,18,4197174,3202771084044⟩,⟨2618,1177,2380,18,4420231,3276657746641⟩,⟨2618,1177,2404,18,4649039,3358081087801⟩,⟨2483,1241,2329,18,4913017,3433039006088⟩,⟨2483,1241,2329,17,4992540,3533243800651⟩]) (by decide +kernel))

theorem snowy17at12 : Summit 12 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2808,1057,2334,19,2471327,2510695358989⟩,⟨2732,1092,2319,19,2828252,2618564838171⟩,⟨2732,1092,2334,19,2952571,2660651146436⟩,⟨2790,1064,2375,18,3130264,2694489500603⟩,⟨2732,1092,2350,18,3297157,2754995230043⟩,⟨2732,1092,2368,18,3471407,2807281199177⟩,⟨2732,1092,2387,18,3644344,2862985203532⟩,⟨2732,1092,2405,18,3794990,2916298458132⟩,⟨2649,1130,2360,18,3981040,2968138491302⟩,⟨2582,1161,2330,18,4167276,3026479459824⟩,⟨2582,1161,2350,18,4360174,3090629633554⟩,⟨2582,1161,2370,18,4541290,3155359175084⟩,⟨2582,1161,2364,17,4829663,3218204030111⟩,⟨2582,1161,2393,17,5135116,3315558627533⟩,⟨2326,1278,1740,0,5170845,3358375981495⟩]) (by decide +kernel))

theorem snowy17at13 : Summit 13 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2773,1044,2276,19,2188990,2307462921708⟩,⟨2604,1017,2183,18,2592311,2011957079923⟩,⟨2756,1051,2336,18,2995464,2528025639066⟩,⟨2697,1078,2309,18,3148089,2574025932495⟩,⟨2697,1078,2326,18,3310002,2621044044158⟩,⟨2697,1078,2343,18,3462700,2668477623286⟩,⟨2697,1078,2359,18,3596598,2713495881926⟩,⟨2623,1048,2298,17,3775750,2460209048289⟩,⟨2697,1078,2371,17,3972442,2806809801536⟩,⟨2697,1078,2391,17,4171855,2865285437551⟩,⟨2697,1078,2411,17,4355647,2924320764291⟩,⟨2547,1145,2319,17,4609948,2984758805288⟩,⟨2547,1145,2344,17,4874447,3064227257271⟩,⟨2413,1205,2272,17,5177102,3129237657484⟩,⟨2291,1260,2212,17,5349150,3184832371492⟩]) (by decide +kernel))

theorem snowy17at14 : Summit 14 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2714,1010,2245,18,2428554,2131428301631⟩,⟨2722,1038,2293,18,2823443,2359768674005⟩,⟨2692,1051,2287,18,2972759,2398234378709⟩,⟨2663,1064,2281,18,3114076,2436920985580⟩,⟨2663,1064,2296,18,3248839,2476669223295⟩,⟨2663,1064,2311,18,3375214,2516733448975⟩,⟨2607,1088,2282,18,3499864,2541637576160⟩,⟨2663,1064,2317,17,3670287,2585463097270⟩,⟨2663,1064,2335,17,3857730,2635152910459⟩,⟨2663,1064,2353,17,4031234,2685348528542⟩,⟨2663,1064,2371,17,4190636,2735989371097⟩,⟨2512,1130,2275,17,4399031,2772793247000⟩,⟨2512,1130,2296,17,4623156,2836078206157⟩,⟨2512,1130,2319,17,4853514,2906094547891⟩,⟨2379,1188,2244,17,5117882,2947876857402⟩,⟨2379,1188,2270,17,5390592,3031562841198⟩,⟨2258,1241,2178,16,5527455,3070905924871⟩]) (by decide +kernel))

theorem snowy17at15 : Summit 15 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2719,1013,2251,18,2450957,2157028401935⟩,⟨2658,1038,2247,18,2825441,2243641566424⟩,⟨2629,1051,2260,18,3130874,2327793661663⟩,⟨2393,956,2061,16,3268339,1613306528815⟩,⟨2688,1026,2312,17,3423358,2400140626514⟩,⟨2629,1051,2284,17,3590097,2437047059947⟩,⟨2629,1051,2301,17,3759655,2481952266446⟩,⟨2629,1051,2318,17,3916876,2527284425871⟩,⟨2629,1051,2334,17,4050833,2570306032133⟩,⟨2479,1115,2236,17,4224257,2587260499578⟩,⟨2479,1115,2253,17,4405921,2635920485720⟩,⟨2479,1115,2272,17,4596218,2690778441876⟩,⟨2479,1115,2291,17,4774144,2746125610229⟩,⟨2479,1115,2282,16,5073329,2797378192876⟩,⟨2345,1172,2211,16,5410541,2851012208124⟩,⟨2225,1223,2154,16,5705760,2897634487607⟩]) (by decide +kernel))

theorem snowy17at16 : Summit 16 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2537,967,2119,17,2604094,1733730497717⟩,⟨2649,987,2238,17,2964806,2060752991910⟩,⟨2686,1001,2279,17,3103627,2212169227960⟩,⟨2626,1025,2248,17,3244674,2234854693230⟩,⟨2597,1038,2241,17,3387537,2270650653743⟩,⟨2597,1038,2256,17,3539828,2308271194810⟩,⟨2597,1038,2271,17,3680770,2346280477262⟩,⟨2597,1038,2285,17,3802688,2382027338350⟩,⟨2541,1061,2256,17,3945006,2405258888966⟩,⟨2447,1100,2201,17,4080928,2422714359921⟩,⟨2447,1100,2214,17,4218219,2458111219820⟩,⟨2447,1100,2228,17,4357005,2496490021953⟩,⟨2447,1100,2242,17,4486504,2535133716420⟩,⟨2447,1100,2230,16,4728533,2571537849069⟩,⟨2447,1100,2253,16,4997840,2637054469722⟩,⟨2313,1156,2179,16,5291265,2673377941062⟩,⟨2313,1156,2207,16,5614734,2757938911823⟩,⟨2085,1250,2069,16,5884065,2718285421004⟩]) (by decide +kernel))

theorem snowy17at17 : Summit 17 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2618,975,2194,17,2757439,1918612221509⟩,⟨2594,1013,2212,17,3117433,2100347078468⟩,⟨2566,1025,2224,17,3437159,2175561615286⟩,⟨2566,1025,2237,17,3554252,2207065667666⟩,⟨2451,979,2143,16,3683912,1858476623586⟩,⟨2509,1048,2220,17,3798971,2257380799483⟩,⟨2496,997,2200,16,3944571,2053346804890⟩,⟨2566,1025,2266,16,4118225,2330802012485⟩,⟨2566,1025,2282,16,4286877,2371351860634⟩,⟨2566,1025,2298,16,4438580,2412324727082⟩,⟨2415,1086,2201,16,4656584,2426260696641⟩,⟨2415,1086,2222,16,4895517,2483410895375⟩,⟨2282,1140,2146,16,5146405,2502083308774⟩,⟨2282,1140,2170,16,5423118,2570950642457⟩,⟨2282,1140,2166,15,5832019,2647782952130⟩,⟨2055,1232,2034,15,6062370,2624366667930⟩]) (by decide +kernel))

theorem snowy17at18 : Summit 18 17 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2623,977,2201,17,2788858,1941070996417⟩,⟨2564,1001,2192,17,3127083,2008491229526⟩,⟨2420,967,2096,16,3427083,1718735830596⟩,⟨2420,967,2107,16,3532400,1741077408310⟩,⟨2529,987,2198,16,3668045,2010182592444⟩,⟨2534,1013,2215,16,3813334,2153709857931⟩,⟨2534,1013,2229,16,3969308,2187319112021⟩,⟨2534,1013,2244,16,4125408,2223607351704⟩,⟨2534,1013,2259,16,4265606,2260273996387⟩,⟨2385,1072,2161,16,4432441,2259471293343⟩,⟨2385,1072,2177,16,4618650,2300808506727⟩,⟨2385,1072,2195,16,4814592,2347711070349⟩,⟨2385,1072,2214,16,5004489,2397803989001⟩,⟨2251,1125,2133,16,5225216,2398539197820⟩,⟨2251,1125,2124,15,5569864,2454388318525⟩,⟨2132,1172,2067,15,5962474,2481493906363⟩,⟨2025,1214,2023,15,6240675,2508714404441⟩]) (by decide +kernel))

theorem snowy17at19 : Summit 19 17 60966000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨19,19,957,957,12815602885,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy17at20 : Summit 20 17 53458000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨20,20,957,957,12081946801,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy17at21 : Summit 21 17 47618000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨21,21,957,957,11479838402,1,1⟩,rfl,rfl,by decide +kernel⟩

end Pine71.Credits
end PartP16FenceRocky1

section PartP16FenceRocky2
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy17at22 : Summit 22 17 42954000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨22,22,957,957,10976297981,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy17at23 : Summit 23 17 39150000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨23,23,957,957,10548920583,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy17at24 : Summit 24 17 35992000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨24,24,957,957,10181632293,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy16at6 : Summit 6 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3782,1357,2984,28,1271172,6276460736929⟩,⟨3737,1340,3009,27,1681928,6312273444615⟩,⟨3745,1377,3074,27,2053265,6976468286848⟩,⟨3725,1388,3082,27,2194176,7119563094582⟩,⟨3688,1408,3077,27,2336024,7271442886131⟩,⟨3653,1427,3073,27,2472692,7422365053324⟩,⟨3618,1446,3069,27,2608008,7575375262129⟩,⟨3618,1446,3090,27,2736408,7703991243172⟩,⟨3618,1446,3094,26,2881039,7825035833407⟩,⟨3618,1446,3116,26,3029810,7963008142790⟩,⟨3618,1446,3139,26,3178555,8108474329363⟩,⟨3618,1446,3161,26,3313758,8248766392237⟩,⟨3618,1446,3163,25,3482745,8381515996982⟩,⟨3618,1446,3188,25,3654585,8545009442440⟩,⟨3435,1545,3098,26,3818963,8877817613260⟩,⟨3435,1545,3123,26,3922710,9054168428476⟩]) (by decide +kernel))

theorem snowy16at7 : Summit 7 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3693,1358,3001,27,1835370,6414898939332⟩,⟨3693,1358,3045,26,2197363,6710472874789⟩,⟨3672,1369,3052,26,2343200,6846465169265⟩,⟨3636,1388,3047,26,2484441,6989338509027⟩,⟨3636,1388,3069,26,2625315,7114619938645⟩,⟨3565,1425,3038,26,2766458,7277051569639⟩,⟨3565,1425,3059,26,2904577,7401921236126⟩,⟨3565,1425,3080,26,3036621,7527809491808⟩,⟨3565,1425,3100,26,3155591,7648636717498⟩,⟨3565,1425,3100,25,3313665,7754910945533⟩,⟨3565,1425,3123,25,3469377,7897135778964⟩,⟨3565,1425,3146,25,3616725,8040555053729⟩,⟨3383,1521,3053,26,3751428,8304323423159⟩,⟨3383,1521,3052,25,3929197,8439007932323⟩,⟨3383,1521,3078,25,4101015,8615916300029⟩]) (by decide +kernel))

theorem snowy16at8 : Summit 8 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3680,1320,2988,26,1885005,6091194887719⟩,⟨3622,1350,3000,26,2240168,6398604595874⟩,⟨3585,1368,2993,26,2372945,6512619215514⟩,⟨3585,1368,3013,26,2497694,6620769559969⟩,⟨3514,1405,2980,26,2626553,6758294656480⟩,⟨3514,1405,2999,26,2749444,6865388944237⟩,⟨3514,1405,3018,26,2867015,6973301915011⟩,⟨3514,1405,3019,25,3007345,7071569234318⟩,⟨3514,1405,3040,25,3154616,7193505173682⟩,⟨3514,1405,3061,25,3294718,7316509232100⟩,⟨3514,1405,3082,25,3427379,7440493044903⟩,⟨3514,1405,3082,24,3593732,7555584583323⟩,⟨3514,1405,3105,24,3759767,7694773589272⟩,⟨3331,1498,3014,25,3920880,7938451535071⟩,⟨3331,1498,3037,25,4082528,8087446945180⟩,⟨3331,1498,3038,24,4279320,8244185168096⟩]) (by decide +kernel))

theorem snowy16at9 : Summit 9 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3468,1244,2790,25,1673333,4674182743599⟩,⟨3592,1321,2947,26,2032910,5892320007438⟩,⟨3500,1367,2928,26,2350773,6156906501658⟩,⟨3572,1331,2986,25,2486286,6230922099762⟩,⟨3464,1385,2940,26,2595391,6365842349429⟩,⟨3535,1349,2995,25,2731606,6431616535719⟩,⟨3464,1385,2962,25,2864738,6566293968138⟩,⟨3464,1385,2981,25,2996833,6670639078674⟩,⟨3464,1385,3000,25,3121596,6776028575437⟩,⟨3464,1385,3019,25,3239758,6882206912885⟩,⟨3464,1385,3017,24,3387582,6973027605193⟩,⟨3464,1385,3038,24,3538973,7093059449909⟩,⟨3464,1385,3059,24,3682488,7214071672604⟩,⟨3280,1476,2964,25,3810338,7399057364737⟩,⟨3280,1476,2961,24,3979356,7513519188782⟩,⟨3280,1476,2985,24,4167207,7663837975082⟩,⟨3280,1476,3011,24,4360841,7828094764532⟩,⟨3115,1557,2916,24,4457625,8005078394000⟩]) (by decide +kernel))

theorem snowy16at10 : Summit 10 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3545,1303,2872,26,1771960,5396850383174⟩,⟨3386,1244,2782,24,2114595,4681724664698⟩,⟨3487,1331,2918,25,2448989,5883863609240⟩,⟨3487,1331,2937,25,2574107,5979085353007⟩,⟨3451,1348,2928,25,2694398,6070933076542⟩,⟨3416,1366,2920,25,2814280,6176817242004⟩,⟨3416,1366,2937,25,2926648,6265948703445⟩,⟨3416,1366,2954,25,3032557,6355858329488⟩,⟨3416,1366,2952,24,3167953,6435850866841⟩,⟨3416,1366,2971,24,3308069,6538223267663⟩,⟨3416,1366,2991,24,3446343,6647104460109⟩,⟨3416,1366,3010,24,3570118,6751350300373⟩,⟨3347,1398,2976,24,3710996,6856479878492⟩,⟨3416,1366,3026,23,3870193,6953424286467⟩,⟨3232,1454,2933,24,4026505,7123349175091⟩,⟨3232,1454,2955,24,4187442,7254883959318⟩,⟨3232,1454,2954,23,4400165,7391073613726⟩,⟨3066,1533,2884,24,4586463,7546372724701⟩,⟨3066,1533,2885,23,4635930,7716584360640⟩]) (by decide +kernel))

theorem snowy16at11 : Summit 11 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3341,1228,2726,24,1952101,4350764447954⟩,⟨3462,1304,2875,25,2277258,5466429118630⟩,⟨3405,1330,2877,25,2570599,5671183361847⟩,⟨3369,1347,2866,25,2673480,5747132641021⟩,⟨3369,1347,2881,25,2770869,5821737196499⟩,⟨3405,1330,2906,24,2895601,5888503251520⟩,⟨3369,1347,2897,24,3017995,5982546939671⟩,⟨3369,1347,2914,24,3141180,6069423273207⟩,⟨3369,1347,2932,24,3265733,6162100766141⟩,⟨3369,1347,2949,24,3375326,6250455132836⟩,⟨3369,1347,2945,23,3514672,6329343859039⟩,⟨3369,1347,2964,23,3660867,6430251773853⟩,⟨3369,1347,2984,23,3806308,6537316627653⟩,⟨3186,1432,2889,24,3928140,6659599014454⟩,⟨3186,1432,2884,23,4097499,6757430467090⟩,⟨3186,1432,2907,23,4285832,6890568017290⟩,⟨3186,1432,2932,23,4479700,7036633743604⟩,⟨3020,1509,2835,23,4694094,7156934010879⟩,⟨3020,1509,2864,23,4814235,7336657677457⟩]) (by decide +kernel))

theorem snowy16at12 : Summit 12 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3345,1229,2737,24,2006639,4400870811335⟩,⟨3301,1260,2750,24,2324772,4652528652180⟩,⟨3395,1296,2861,24,2625128,5401634530847⟩,⟨3358,1312,2850,24,2739690,5471157037637⟩,⟨3323,1329,2841,24,2854618,5558188893416⟩,⟨3323,1329,2857,24,2969379,5635783131832⟩,⟨3323,1329,2873,24,3079382,5713904863752⟩,⟨3323,1329,2888,24,3177186,5787667912666⟩,⟨3323,1329,2884,23,3304989,5857006891351⟩,⟨3323,1329,2901,23,3438736,5942255596399⟩,⟨3323,1329,2919,23,3570961,6033418769080⟩,⟨3323,1329,2937,23,3695995,6125245992802⟩,⟨3323,1329,2954,23,3805243,6212567420549⟩,⟨3139,1412,2832,23,3946730,6282044041335⟩,⟨3139,1412,2851,23,4102749,6386136731107⟩,⟨3139,1412,2872,23,4265238,6502204309068⟩,⟨3139,1412,2894,23,4427861,6624755242954⟩,⟨3139,1412,2891,22,4655394,6746071945434⟩,⟨2975,1486,2799,22,4911572,6875205995944⟩,⟨2826,1553,2721,22,4992540,6968672880649⟩]) (by decide +kernel))

theorem snowy16at13 : Summit 13 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3103,1141,2558,22,2178434,3331424223473⟩,⟨3371,1270,2825,24,2488460,5045847517815⟩,⟨3279,1311,2794,24,2745071,5199542631733⟩,⟨3279,1311,2808,24,2842573,5264180351808⟩,⟨3279,1311,2822,24,2936133,5329214604310⟩,⟨3352,1279,2872,23,3049925,5393431816008⟩,⟨3279,1311,2833,23,3163586,5460290886812⟩,⟨3279,1311,2849,23,3286670,5536538578662⟩,⟨3279,1311,2865,23,3403447,5613383646521⟩,⟨3279,1311,2881,23,3512971,5690862546977⟩,⟨3279,1311,2896,23,3608160,5763958229942⟩,⟨3279,1311,2888,22,3742725,5824308733821⟩,⟨3279,1311,2905,22,3880215,5908851854326⟩,⟨3094,1392,2808,23,4005726,5979658573112⟩,⟨3094,1392,2825,23,4132866,6068937177835⟩,⟨3094,1392,2819,22,4318318,6160025637727⟩,⟨3094,1392,2843,22,4520415,6289619103183⟩,⟨3094,1392,2869,22,4728605,6431296784627⟩,⟨2930,1464,2774,22,4966892,6520185570373⟩,⟨2782,1529,2695,22,5170845,6586674479215⟩]) (by decide +kernel))

theorem snowy16at14 : Summit 14 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3271,1278,2753,24,2495554,4785054282906⟩,⟨3307,1263,2802,23,2778629,4956815075394⟩,⟨3307,1263,2817,23,2887292,5022553289164⟩,⟨3271,1278,2805,23,2997258,5079046614616⟩,⟨3235,1294,2793,23,3104585,5142661553705⟩,⟨3235,1294,2807,23,3207299,5206405415517⟩,⟨3235,1294,2821,23,3304333,5270639198408⟩,⟨3235,1294,2834,23,3388647,5330678984818⟩,⟨3235,1294,2826,22,3504118,5382507926174⟩,⟨3235,1294,2841,22,3627772,5453108611203⟩,⟨3235,1294,2857,22,3752930,5528899956073⟩,⟨3235,1294,2873,22,3871426,5605185812095⟩,⟨3167,1323,2838,22,4013138,5674095618986⟩,⟨3052,1372,2771,22,4164238,5735929903721⟩,⟨3052,1372,2791,22,4332115,5838228718872⟩,⟨3052,1372,2812,22,4499474,5946534883700⟩,⟨2886,1443,2711,22,4682982,5982435865249⟩,⟨2886,1443,2735,22,4886564,6112629612302⟩,⟨2886,1443,2733,21,5159886,6250730647574⟩,⟨2739,1505,2658,21,5349150,6319819673923⟩]) (by decide +kernel))

theorem snowy16at15 : Summit 15 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3007,1120,2508,21,2448470,3105693094002⟩,⟨3265,1247,2764,23,2722415,4680543732439⟩,⟨3193,1277,2744,23,2963454,4801517107409⟩,⟨3193,1277,2757,23,3056874,4857847711017⟩,⟨3193,1277,2769,23,3139251,4910145127816⟩,⟨3105,1241,2697,22,3237521,4426539920187⟩,⟨3149,1259,2742,22,3342384,4739321737620⟩,⟨3193,1277,2789,22,3459016,5078858287854⟩,⟨3193,1277,2804,22,3574987,5146370440463⟩,⟨3193,1277,2819,22,3684930,5214311052127⟩,⟨3193,1277,2833,22,3780719,5278105355533⟩,⟨3091,1319,2769,22,3903063,5305334869926⟩,⟨3010,1353,2725,22,4023762,5353115736906⟩,⟨3010,1353,2741,22,4157105,5430786369266⟩,⟨3010,1353,2758,22,4291481,5513898592802⟩,⟨3010,1353,2775,22,4419496,5597562631420⟩,⟨3010,1353,2767,21,4622874,5679399645880⟩,⟨3010,1353,2792,21,4838938,5805892202018⟩,⟨2844,1422,2696,21,5090013,5863444507206⟩,⟨2697,1482,2618,21,5361421,5895093661782⟩,⟨2565,1538,2523,20,5527455,5926003146659⟩]) (by decide +kernel))

theorem snowy16at16 : Summit 16 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3244,1222,2718,23,2495076,4327641830044⟩,⟨3188,1245,2712,23,2748611,4451155875893⟩,⟨3188,1216,2729,22,3008488,4389406078625⟩,⟨3224,1230,2768,22,3106619,4644493764495⟩,⟨3153,1260,2728,22,3206695,4687167725638⟩,⟨3153,1260,2741,22,3309811,4742498191914⟩,⟨3153,1260,2754,22,3408473,4798147846219⟩,⟨3153,1260,2767,22,3502354,4854114444813⟩,⟨3153,1260,2779,22,3583597,4906055234065⟩,⟨3084,1288,2738,22,3679405,4929364596370⟩,⟨3050,1301,2725,22,3775623,4964744616310⟩,⟨3153,1260,2793,21,3898243,5057842620287⟩,⟨3153,1260,2808,21,4022105,5124660441768⟩,⟨3153,1260,2823,21,4137298,5191962116623⟩,⟨2968,1335,2700,21,4288395,5203934072836⟩,⟨2968,1335,2719,21,4461630,5294468513259⟩,⟨2968,1335,2740,21,4642530,5395324075601⟩,⟨2968,1335,2762,21,4823224,5501856113294⟩,⟨2805,1401,2664,21,5037514,5522039160571⟩,⟨2805,1401,2662,20,5329958,5655456794126⟩,⟨2525,1514,2489,20,5644128,5542955124068⟩,⟨2525,1514,2494,19,5705760,5741499704746⟩]) (by decide +kernel))

theorem snowy16at17 : Summit 17 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3189,1187,2686,22,2671885,4037202483709⟩,⟨3185,1215,2716,22,2927023,4331521371724⟩,⟨3113,1244,2693,22,3159760,4431032882590⟩,⟨3113,1244,2704,22,3242115,4475859115427⟩,⟨3113,1244,2715,22,3320920,4520909052398⟩,⟨3027,1209,2642,21,3411299,4070986373415⟩,⟨3077,1257,2710,22,3481050,4588189659921⟩,⟨3070,1226,2694,21,3580797,4387793373246⟩,⟨3113,1244,2738,21,3683049,4697512684632⟩,⟨3113,1244,2751,21,3791479,4752476749885⟩,⟨3113,1244,2764,21,3894446,4807747210046⟩,⟨3113,1244,2777,21,3991034,4863330381187⟩,⟨2992,1291,2699,21,4119396,4868981444270⟩,⟨2928,1317,2668,21,4257487,4917274344417⟩,⟨2928,1317,2685,21,4405511,4994643086248⟩,⟨2928,1317,2703,21,4554578,5077143479216⟩,⟨2928,1317,2695,20,4756537,5159070894427⟩,⟨2928,1317,2719,20,4983517,5272261789021⟩,⟨2764,1382,2624,20,5241408,5305459454738⟩,⟨2619,1439,2547,20,5523155,5322582041568⟩,⟨2487,1491,2451,19,5884065,5326074369674⟩]) (by decide +kernel))

theorem snowy16at18 : Summit 18 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3109,1214,2660,22,2921736,4106845075121⟩,⟨3074,1228,2662,22,3127508,4202216728863⟩,⟨3066,1197,2662,21,3336483,4070496061276⟩,⟨3031,1210,2647,21,3425445,4096685321107⟩,⟨3074,1228,2689,21,3512739,4381721880567⟩,⟨3074,1228,2700,21,3603682,4425950448362⟩,⟨3074,1228,2711,21,3690491,4470395585610⟩,⟨3074,1228,2722,21,3772915,4515055994086⟩,⟨3004,1254,2680,21,3869815,4522365054203⟩,⟨2986,1262,2679,21,3972320,4573401249049⟩,⟨2890,1299,2620,21,4060673,4574804553211⟩,⟨2890,1299,2631,21,4158798,4622256745598⟩,⟨2890,1299,2643,21,4260525,4674276344330⟩,⟨2890,1299,2656,21,4365568,4730926652257⟩,⟨2890,1299,2644,20,4528915,4786188380093⟩,⟨2890,1299,2663,20,4712970,4871035649896⟩,⟨2890,1299,2685,20,4913458,4970130027000⟩,⟨2727,1362,2588,20,5139442,4975968428954⟩,⟨2727,1362,2615,20,5385501,5103777475678⟩,⟨2580,1418,2504,19,5717172,5094929706471⟩,⟨2450,1469,2445,19,6062370,5126081150867⟩]) (by decide +kernel))

theorem snowy16at19 : Summit 19 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3035,1213,2603,22,2891311,3885284702641⟩,⟨3095,1181,2660,21,3143343,3961755286579⟩,⟨3070,1199,2652,21,3232038,4045904576068⟩,⟨3070,1199,2662,21,3312618,4083581474937⟩,⟨3035,1213,2646,21,3392012,4112458624799⟩,⟨3035,1213,2656,21,3472209,4150844729934⟩,⟨3035,1213,2665,21,3541431,4185542933282⟩,⟨3035,1213,2674,21,3607275,4220383256733⟩,⟨3035,1213,2682,21,3662125,4251471221393⟩,⟨2966,1239,2638,21,3738687,4248753470272⟩,⟨2966,1239,2647,21,3808013,4284488130965⟩,⟨3035,1213,2685,20,3890288,4346466327138⟩,⟨3035,1213,2695,20,3984157,4386333549713⟩,⟨3035,1213,2706,20,4081062,4430388565882⟩,⟨3035,1213,2717,20,4172347,4474652899634⟩,⟨2966,1239,2677,20,4300493,4496099109019⟩,⟨2852,1282,2608,20,4446857,4505383653698⟩,⟨2852,1282,2625,20,4607647,4577808008219⟩,⟨2852,1282,2644,20,4777056,4659416503309⟩,⟨2688,1344,2542,20,4951787,4632261975404⟩,⟨2688,1344,2563,20,5145444,4726509592579⟩,⟨2688,1344,2557,19,5430550,4828713025390⟩,⟨2544,1398,2482,19,5744704,4837498343036⟩,⟨2414,1447,2388,18,6151661,4840625854436⟩,⟨2296,1491,2309,17,6240675,4870801578574⟩]) (by decide +kernel))

theorem snowy16at20 : Summit 20 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3034,1185,2607,21,3080233,3793116744208⟩,⟨2998,1198,2605,21,3273474,3864038606681⟩,⟨2875,1148,2516,20,3443474,3327503665937⟩,⟨2963,1211,2608,21,3495791,3954216049182⟩,⟨2881,1177,2534,20,3569924,3551941120518⟩,⟨2957,1181,2606,20,3709266,3832498719168⟩,⟨2998,1198,2646,20,3792651,4091546680081⟩,⟨2998,1198,2655,20,3872253,4125838517585⟩,⟨2998,1198,2665,20,3956206,4164103079550⟩,⟨2998,1198,2675,20,4035284,4202537814515⟩,⟨2896,1235,2608,20,4139614,4187169179794⟩,⟨2878,1242,2607,20,4252842,4229082813432⟩,⟨2814,1266,2573,20,4368167,4248855862730⟩,⟨2814,1266,2587,20,4497454,4305834593672⟩,⟨2814,1266,2602,20,4627689,4367352144030⟩,⟨2814,1266,2617,20,4749180,4429419619537⟩,⟨2814,1266,2605,19,4957357,4489368392062⟩,⟨2653,1325,2509,19,5189358,4474456913165⟩,⟨2653,1325,2535,19,5450670,4588851186959⟩,⟨2508,1378,2457,19,5731691,4577523706376⟩,⟨2379,1426,2360,18,6106876,4557128354264⟩,⟨2262,1469,2279,17,6418980,4568440836281⟩]) (by decide +kernel))

theorem snowy16at21 : Summit 21 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2996,1171,2573,21,3024923,3590887529755⟩,⟨2694,1077,2337,19,3208393,2501439630230⟩,⟨2991,1141,2595,20,3379696,3551386336885⟩,⟨2955,1154,2575,20,3447075,3559817387865⟩,⟨2963,1158,2592,20,3539880,3641980171397⟩,⟨2938,1175,2584,20,3637881,3716368971436⟩,⟨2960,1184,2608,20,3704549,3858821063762⟩,⟨2960,1184,2616,20,3771573,3888000533166⟩,⟨2960,1184,2624,20,3835518,3917287697418⟩,⟨2926,1196,2606,20,3909383,3926507616224⟩,⟨2859,1220,2565,20,3984664,3922967933495⟩,⟨2859,1220,2574,20,4065533,3956907964951⟩,⟨2841,1226,2570,20,4145640,3979007811512⟩,⟨2779,1249,2534,20,4221082,3982796561666⟩,⟨2779,1249,2543,20,4304456,4017660119290⟩,⟨2779,1249,2553,20,4392423,4056561565675⟩,⟨2779,1249,2563,20,4473857,4095722486590⟩,⟨2779,1249,2547,19,4621931,4131772594916⟩,⟨2779,1249,2564,19,4797457,4199950083468⟩,⟨2779,1249,2583,19,4981389,4276730585411⟩,⟨2616,1308,2483,19,5183650,4245523161350⟩,⟨2616,1308,2506,19,5409033,4342300635513⟩,⟨2473,1359,2395,18,5721513,4305875947058⟩,⟨2344,1405,2332,18,6055825,4287586350539⟩,⟨2228,1447,2248,17,6496848,4275599117653⟩,⟨2228,1447,2256,16,6597285,4480739863310⟩]) (by decide +kernel))

theorem snowy16at22 : Summit 22 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2926,1169,2538,21,3123697,3459403147340⟩,⟨2987,1139,2584,20,3315573,3502788212662⟩,⟨2904,1160,2546,20,3517869,3495496601260⟩,⟨2926,1169,2579,20,3657462,3662436222881⟩,⟨2891,1181,2559,20,3716125,3663225847325⟩,⟨2857,1193,2541,20,3771933,3670198852959⟩,⟨2857,1193,2547,20,3821982,3691596400136⟩,⟨2825,1205,2529,20,3868349,3697535725505⟩,⟨2825,1205,2535,20,3920301,3719168719816⟩,⟨2825,1205,2541,20,3970161,3740862772010⟩,⟨2825,1205,2547,20,4015949,3762660942452⟩,⟨2886,1153,2574,19,4076656,3621369417912⟩,⟨2926,1169,2611,19,4139412,3854419095411⟩,⟨2926,1169,2618,19,4206877,3879812630224⟩,⟨2926,1169,2625,19,4270034,3905285984496⟩,⟨2857,1193,2581,19,4375669,3898490285657⟩,⟨2744,1233,2509,19,4489730,3878661120745⟩,⟨2744,1233,2522,19,4624674,3928333704803⟩,⟨2744,1233,2537,19,4770855,3986002338288⟩,⟨2744,1233,2554,19,4928229,4051813495395⟩,⟨2583,1290,2452,19,5089439,4000456164983⟩,⟨2583,1290,2470,19,5264325,4072644171267⟩,⟨2583,1290,2460,18,5539238,4149983036513⟩,⟨2439,1340,2383,18,5841889,4127860777879⟩,⟨2310,1386,2286,17,6237746,4104493042687⟩,⟨2196,1426,2242,17,6672450,4113843997185⟩,⟨2092,1463,2171,16,6775590,4125972971584⟩]) (by decide +kernel))

end Pine71.Credits
end PartP16FenceRocky2

section PartP16FenceRocky3
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy16at23 : Summit 23 16 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨2925,1143,2531,20,3259240,3349999920540⟩,⟨2890,1156,2525,20,3422268,3402307863267⟩,⟨2855,1167,2516,20,3561239,3433189483748⟩,⟨2855,1167,2522,20,3606590,3453441968821⟩,⟨2471,1010,2181,17,3665110,1942806882087⟩,⟨2570,1073,2281,18,3711296,2385691277448⟩,⟨2810,1124,2490,19,3808683,3175141882760⟩,⟨2850,1140,2524,19,3861922,3374819855352⟩,⟨2850,1140,2530,19,3914402,3394577308769⟩,⟨2890,1156,2565,19,3960386,3608901181433⟩,⟨2890,1156,2570,19,4009101,3626207730897⟩,⟨2890,1156,2576,19,4064726,3647028800768⟩,⟨2890,1156,2582,19,4117351,3667907756395⟩,⟨2855,1167,2562,19,4194020,3665218793516⟩,⟨2822,1179,2546,19,4279160,3681927216866⟩,⟨2772,1196,2519,19,4381335,3687861190977⟩,⟨2710,1218,2484,19,4479515,3691667356730⟩,⟨2710,1218,2495,19,4587332,3732016469184⟩,⟨2710,1218,2507,19,4699236,3776262277140⟩,⟨2710,1218,2520,19,4814773,3824462095118⟩,⟨2710,1218,2506,18,5005280,3873431501189⟩,⟨2710,1218,2526,18,5218347,3949809300224⟩,⟨2549,1273,2429,18,5458499,3912537264721⟩,⟨2549,1273,2455,18,5724979,4015961128504⟩,⟨2279,1366,2251,17,6070409,3831565644534⟩,⟨2279,1366,2286,17,6476491,3977568730082⟩,⟨2164,1406,2205,16,6953895,3979243343495⟩]) (by decide +kernel))

theorem snowy16at24 : Summit 24 16 135000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3899,1558,3412,27,3458800,11334886168511⟩,⟨4025,1571,3526,27,3590506,12493157871338⟩,⟨3949,1579,3493,27,3738763,12324153387372⟩,⟨3994,1597,3547,27,3875670,13083851093613⟩,⟨3945,1612,3519,27,3931993,13063955969732⟩,⟨3898,1628,3493,27,3990978,13073611635139⟩,⟨3898,1628,3513,27,4117393,13258519097389⟩,⟨3851,1643,3486,27,4168557,13240623158359⟩,⟨3719,1605,3373,26,4235612,11844405615779⟩,⟨3737,1680,3420,27,4272764,13183760600951⟩,⟨3817,1613,3461,26,4350715,12752588964648⟩,⟨3825,1651,3479,26,4441564,13527961989241⟩,⟨3737,1680,3427,26,4528547,13487646572209⟩,⟨3737,1680,3441,26,4634431,13623740295777⟩,⟨3737,1680,3457,26,4749961,13780040995605⟩,⟨3737,1680,3474,26,4868249,13946997573701⟩,⟨3737,1680,3492,26,4989415,14124762558719⟩,⟨3737,1680,3482,25,5154309,14302585456605⟩,⟨3511,1754,3339,25,5339233,14040085521762⟩,⟨3511,1754,3366,25,5543398,14320752266360⟩,⟨3310,1819,3215,24,5788225,14036749268775⟩,⟨3310,1819,3249,24,6065586,14402252611407⟩,⟨3130,1878,3121,23,6413480,14202257816626⟩,⟨2970,1930,3013,22,6831384,14062739129751⟩,⟨2970,1930,3028,21,7132200,14667366439011⟩]) (by decide +kernel))

theorem snowy16at25 : Summit 25 16 113624000000000000 :=
  Summit.plain (x:=⟨25,25,960,960,8646247388,1,1⟩) (by decide +kernel)

theorem snowy16at26 : Summit 26 16 51858000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨26,26,1000,1000,11389680471,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy16at27 : Summit 27 16 45772000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨27,27,1040,1040,10693042894,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy16at28 : Summit 28 16 41220000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨28,28,1080,1080,10141882626,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy16at29 : Summit 29 16 37709000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨29,29,1120,1120,9696320464,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy16at30 : Summit 30 16 34931000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨30,30,1160,1160,9329519033,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy16at31 : Summit 31 16 32691000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨31,31,1200,1200,9023600030,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy15at5 : Summit 5 15 65000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3248,1165,2605,25,1501678,3346243365117⟩,⟨3185,1200,2609,25,1840047,3534135764314⟩,⟨3185,1200,2628,25,1964099,3598274527469⟩,⟨3169,1209,2634,25,2081669,3666015441891⟩,⟨3109,1242,2607,25,2195733,3747141645337⟩,⟨3109,1242,2623,25,2304705,3804285204113⟩,⟨3109,1242,2639,25,2407937,3861942654373⟩,⟨3109,1242,2654,25,2498715,3916425785465⟩,⟨3109,1242,2653,24,2622937,3963730964606⟩,⟨3109,1242,2671,24,2753370,4030344138237⟩,⟨3109,1242,2689,24,2877166,4097482412060⟩,⟨3109,1242,2706,24,2986306,4161414358038⟩,⟨3109,1242,2705,23,3131800,4221848088487⟩,⟨3109,1242,2724,23,3277258,4294983465787⟩,⟨3109,1242,2744,23,3420962,4372597463838⟩,⟨2954,1328,2668,24,3558973,4548279859478⟩,⟨2954,1328,2202,0,3566100,4606416747853⟩]) (by decide +kernel))

theorem snowy15at6 : Summit 6 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4686,1681,3776,36,1571824,14711681933425⟩,⟨4640,1706,3801,36,1847823,15339255708568⟩,⟨4568,1744,3804,36,2112388,15971189619639⟩,⟨4613,1720,3846,35,2219982,16135600850714⟩,⟨4613,1720,3868,35,2323857,16364249741309⟩,⟨4480,1792,3804,36,2415492,16758611807133⟩,⟨4480,1792,3823,36,2502648,16966155841187⟩,⟨4480,1792,3826,35,2599835,17153730521069⟩,⟨4480,1792,3846,35,2699285,17375908807969⟩,⟨4480,1792,3866,35,2795589,17599451882469⟩,⟨4480,1792,3886,35,2888425,17824344528569⟩,⟨4480,1792,3888,34,2997868,18029857945640⟩,⟨4480,1792,3909,34,3104303,18270213823511⟩,⟨4480,1792,3930,34,3206925,18512044791100⟩,⟨4480,1792,3950,34,3300420,18743713682900⟩,⟨4480,1792,3950,33,3419769,18958139418147⟩,⟨4254,1913,3844,35,3516340,19569242619180⟩,⟨4254,1913,3844,34,3644503,19814866795018⟩,⟨4254,1913,3869,34,3744405,20132123406247⟩]) (by decide +kernel))

theorem snowy15at7 : Summit 7 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4571,1682,3712,36,1666018,14110698528750⟩,⟨4571,1682,3758,35,1940953,14642065880303⟩,⟨4501,1718,3760,35,2200789,15220030927505⟩,⟨4501,1718,3780,35,2295639,15420954891915⟩,⟨4457,1741,3767,35,2391060,15657390073474⟩,⟨4412,1764,3753,35,2483079,15883899537132⟩,⟨4412,1764,3771,35,2569989,16072869504138⟩,⟨4412,1764,3789,35,2654050,16262919941700⟩,⟨4412,1764,3791,34,2754474,16442521113350⟩,⟨4412,1764,3810,34,2851614,16646518897605⟩,⟨4412,1764,3830,34,2950467,16862546228975⟩,⟨4412,1764,3849,34,3040755,17068987072632⟩,⟨4412,1764,3849,33,3147117,17255692896988⟩,⟨4412,1764,3870,33,3257434,17487886965291⟩,⟨4412,1764,3891,33,3363487,17721514807402⟩,⟨4412,1764,3911,33,3459766,17945333200202⟩,⟨4184,1882,3780,34,3565556,18407957791540⟩,⟨4184,1882,3801,34,3674315,18659692456569⟩,⟨4184,1882,3801,33,3809257,18907352383202⟩,⟨4184,1882,3827,33,3922710,19224753875020⟩]) (by decide +kernel))

theorem snowy15at8 : Summit 8 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4506,1657,3676,35,1773833,13501697740830⟩,⟨4459,1680,3694,35,2025820,13997351205483⟩,⟨4479,1670,3746,34,2274687,14447540693386⟩,⟨4434,1693,3732,34,2372887,14669674619188⟩,⟨4434,1693,3751,34,2465243,14854718105612⟩,⟨4345,1738,3703,34,2553745,15089128339428⟩,⟨4345,1738,3721,34,2645872,15271124779481⟩,⟨4345,1738,3739,34,2735133,15454180672980⟩,⟨4345,1738,3756,34,2816505,15628030854456⟩,⟨4345,1738,3756,33,2913547,15791444775829⟩,⟨4345,1738,3775,33,3014330,15988987747004⟩,⟨4345,1738,3794,33,3111612,16187693824710⟩,⟨4345,1738,3812,33,3200222,16377003257085⟩,⟨4345,1738,3811,32,3306290,16558294344525⟩,⟨4345,1738,3831,32,3416495,16772335717825⟩,⟨4345,1738,3851,32,3522324,16987641695875⟩,⟨4117,1852,3722,33,3632555,17391266520931⟩,⟨4117,1852,3743,33,3749262,17632397496824⟩,⟨4117,1852,3765,33,3867101,17886685221018⟩,⟨4117,1852,3766,32,4018786,18149375666059⟩,⟨4117,1852,3794,32,4101015,18480451304399⟩]) (by decide +kernel))

theorem snowy15at9 : Summit 9 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4490,1610,3656,34,1783898,12752183196870⟩,⟨4396,1656,3639,34,2047084,13243126582129⟩,⟨4370,1668,3666,34,2272958,13661888877954⟩,⟨4416,1646,3704,33,2367697,13801924197489⟩,⟨4281,1712,3636,34,2449434,14024934164893⟩,⟨4281,1712,3652,34,2528791,14178202110973⟩,⟨4370,1668,3719,33,2618788,14279762136578⟩,⟨4281,1712,3670,33,2705916,14494381739358⟩,⟨4281,1712,3687,33,2796300,14660787944504⟩,⟨4281,1712,3704,33,2883783,14828113382806⟩,⟨4281,1712,3721,33,2968233,14996350076165⟩,⟨4281,1712,3737,33,3044279,15155515572485⟩,⟨4281,1712,3734,32,3141800,15295583193083⟩,⟨4281,1712,3752,32,3239224,15477495225911⟩,⟨4281,1712,3770,32,3333001,15660414913643⟩,⟨4281,1712,3788,32,3422494,15844331636207⟩,⟨4173,1764,3724,32,3532552,16075380230018⟩,⟨4281,1712,3804,31,3640239,16209638694792⟩,⟨4053,1822,3675,32,3755221,16542521147841⟩,⟨4053,1822,3697,32,3882069,16786121827775⟩,⟨4053,1822,3720,32,4010181,17042396615018⟩,⟨4053,1822,3721,31,4169212,17305981219056⟩,⟨3847,1922,3621,32,4279320,17637458950024⟩]) (by decide +kernel))

theorem snowy15at10 : Summit 10 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4333,1632,3591,34,2032075,12485157276972⟩,⟨4354,1623,3639,33,2265457,12877380263788⟩,⟨4307,1645,3646,33,2477518,13254663974034⟩,⟨4263,1666,3629,33,2559042,13406087355048⟩,⟨4218,1687,3612,33,2642142,13555997835026⟩,⟨4218,1687,3627,33,2718188,13695557046031⟩,⟨4218,1687,3642,33,2791643,13835813644976⟩,⟨4218,1687,3640,32,2878762,13965556945949⟩,⟨4218,1687,3656,32,2967410,14117461937821⟩,⟨4218,1687,3672,32,3053099,14270157731421⟩,⟨4218,1687,3688,32,3135819,14423637782365⟩,⟨4218,1687,3704,32,3214979,14577895366045⟩,⟨4218,1687,3700,31,3311361,14715010837741⟩,⟨4218,1687,3717,31,3408446,14881536068505⟩,⟨4218,1687,3735,31,3507238,15058808605302⟩,⟨4218,1687,3752,31,3596506,15227122264009⟩,⟨3989,1794,3619,32,3690148,15446372529271⟩,⟨3989,1794,3637,32,3790112,15635191930071⟩,⟨3989,1794,3634,31,3922250,15827775360164⟩,⟨3989,1794,3657,31,4059415,16074150660016⟩,⟨3989,1794,3682,31,4203417,16343752259342⟩,⟨3783,1891,3555,31,4362571,16570445871668⟩,⟨3783,1891,3584,31,4457625,16901186708431⟩]) (by decide +kernel))

theorem snowy15at11 : Summit 11 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4294,1600,3570,33,2134038,11970844149786⟩,⟨4294,1600,3598,32,2354538,12308068084404⟩,⟨4248,1621,3605,32,2571653,12663704422345⟩,⟨4248,1621,3621,32,2653598,12802682889673⟩,⟨4158,1662,3569,32,2731908,12932146115427⟩,⟨4158,1662,3584,32,2813283,13066846068897⟩,⟨4158,1662,3599,32,2892077,13202228096302⟩,⟨4158,1662,3613,32,2963020,13329195748253⟩,⟨4158,1662,3626,32,3026116,13447618964561⟩,⟨4158,1662,3621,31,3113071,13557394656348⟩,⟨4158,1662,3637,31,3203953,13705271873372⟩,⟨4158,1662,3653,31,3291432,13853912355996⟩,⟨4158,1662,3669,31,3375295,14003309537308⟩,⟨4158,1662,3684,31,3449589,14144050633297⟩,⟨4158,1662,3677,30,3545116,14261108045557⟩,⟨4158,1662,3694,30,3645342,14423243982864⟩,⟨3927,1767,3561,31,3747351,14607631082279⟩,⟨3927,1767,3579,31,3855174,14789418468534⟩,⟨3927,1767,3599,31,3970595,14992538577979⟩,⟨3927,1767,3597,30,4116519,15200448637308⟩,⟨3927,1767,3622,30,4270789,15460065675304⟩,⟨3723,1860,3498,30,4440819,15655292754395⟩,⟨3723,1860,3527,30,4625644,15973794643197⟩,⟨3537,1944,2636,0,4635930,16037202500812⟩]) (by decide +kernel))

theorem snowy15at12 : Summit 12 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4244,1560,3518,32,2123301,11122224848879⟩,⟨4234,1579,3553,32,2345037,11647261600666⟩,⟨4143,1619,3523,32,2542723,11932057268462⟩,⟨4098,1639,3522,32,2710454,12192727105186⟩,⟨4098,1639,3535,32,2776161,12304218398398⟩,⟨4143,1619,3564,31,2855060,12407687689789⟩,⟨4098,1639,3545,31,2932008,12528097408370⟩,⟨4098,1639,3559,31,3011267,12650442401777⟩,⟨4098,1639,3573,31,3087900,12773363836672⟩,⟨4098,1639,3587,31,3161738,12896857782275⟩,⟨4098,1639,3600,31,3227220,13012039844225⟩,⟨4098,1639,3593,30,3308736,13112304894189⟩,⟨4098,1639,3608,30,3399374,13247118291284⟩,⟨4098,1639,3623,30,3486442,13382582645408⟩,⟨4098,1639,3639,30,3573826,13528103837256⟩,⟨4012,1676,3590,30,3677877,13653147548371⟩,⟨3869,1740,3523,31,3754574,13798877176645⟩,⟨3869,1740,3515,30,3861218,13925228185851⟩,⟨3869,1740,3534,30,3981963,14110639428014⟩,⟨3869,1740,3555,30,4109942,14316794116956⟩,⟨3869,1740,3577,30,4239447,14534141594691⟩,⟨3869,1740,3576,29,4409141,14759447219551⟩,⟨3662,1831,3451,29,4595873,14920511132933⟩,⟨3662,1831,3482,29,4800347,15249724653315⟩,⟨3311,1986,2468,0,4814235,14974979402736⟩]) (by decide +kernel))

theorem snowy15at13 : Summit 13 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4130,1577,3454,32,2226298,10832917573519⟩,⟨4176,1557,3512,31,2432101,11133695237711⟩,⟨4130,1577,3513,31,2624418,11403310409340⟩,⟨4084,1596,3493,31,2700152,11493417787202⟩,⟨4084,1596,3506,31,2770531,11599226469521⟩,⟨4040,1616,3486,31,2838150,11702102262316⟩,⟨4040,1616,3498,31,2903353,11801774868451⟩,⟨4040,1616,3510,31,2966422,11901862203928⟩,⟨4040,1616,3521,31,3021938,11993971337831⟩,⟨3992,1596,3482,30,3117780,11530655133362⟩,⟨4040,1616,3531,30,3196838,12223607586798⟩,⟨4040,1616,3544,30,3272408,12334531898706⟩,⟨4040,1616,3558,30,3350797,12454525087588⟩,⟨4040,1616,3571,30,3420569,12566443864366⟩,⟨4040,1616,3583,30,3479152,12670491009979⟩,⟨3954,1652,3530,30,3565452,12733459141347⟩,⟨4040,1616,3588,29,3649426,12886621520272⟩,⟨3811,1714,3453,30,3728861,12933756358791⟩,⟨3811,1714,3467,30,3817780,13062948245516⟩,⟨3811,1714,3483,30,3915130,13211288380394⟩,⟨3811,1714,3477,29,4035023,13362871243414⟩,⟨3811,1714,3498,29,4174520,13561531747834⟩,⟨3811,1714,3521,29,4320330,13780681336560⟩,⟨3606,1802,3394,29,4479357,13858329746042⟩,⟨3606,1802,3420,29,4650537,14118971719288⟩,⟨3606,1802,3423,28,4867740,14414364172076⟩,⟨3422,1881,3322,28,4992540,14523349109445⟩]) (by decide +kernel))

theorem snowy15at14 : Summit 14 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4106,1530,3424,31,2232460,10128773122913⟩,⟨4074,1555,3439,31,2442983,10542569504338⟩,⟨4029,1574,3439,31,2619951,10777559248156⟩,⟨4074,1555,3484,30,2777843,11000776974306⟩,⟨4029,1574,3463,30,2849793,11084845999164⟩,⟨4029,1574,3475,30,2918998,11179799840085⟩,⟨3985,1593,3455,30,2987417,11271675571742⟩,⟨3985,1593,3467,30,3057442,11368392856844⟩,⟨3985,1593,3479,30,3125183,11465514000998⟩,⟨3985,1593,3490,30,3185102,11554894620108⟩,⟨3985,1593,3501,30,3242584,11644611021199⟩,⟨3985,1593,3511,30,3291753,11726461287014⟩,⟨3985,1593,3501,29,3366449,11796858204934⟩,⟨3985,1593,3513,29,3440449,11896612360369⟩,⟨3985,1593,3526,29,3517348,12005131446747⟩,⟨3985,1593,3539,29,3590859,12114117665420⟩,⟨3985,1593,3551,29,3654796,12215132186387⟩,⟨3876,1638,3481,29,3748036,12268176384662⟩,⟨3835,1655,3466,29,3847714,12380368388612⟩,⟨3755,1689,3424,29,3952302,12492278377723⟩,⟨3755,1689,3441,29,4062707,12644873228807⟩,⟨3755,1689,3460,29,4181119,12816443269462⟩,⟨3755,1689,3456,28,4329972,12995102239582⟩,⟨3755,1689,3480,28,4488565,13217697418566⟩,⟨3551,1774,3355,28,4668403,13282793746023⟩,⟨3551,1774,3384,28,4865538,13564673168589⟩,⟨3366,1851,3279,28,5081092,13597206487035⟩,⟨3201,1919,3163,27,5170845,13573567956330⟩]) (by decide +kernel))

theorem snowy15at15 : Summit 15 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3821,1437,3200,29,2300687,7789736783624⟩,⟨4067,1516,3433,30,2515754,10121050500096⟩,⟨3975,1553,3401,30,2721716,10336609818656⟩,⟨3975,1553,3412,30,2783711,10419374929418⟩,⟨3975,1553,3423,30,2843522,10502543575047⟩,⟨3931,1571,3401,30,2901690,10559462034556⟩,⟨3931,1571,3411,30,2957143,10636208409111⟩,⟨3931,1571,3421,30,3010780,10713229682766⟩,⟨3931,1571,3430,30,3057096,10782782924336⟩,⟨3876,1549,3380,29,3122482,10248430624424⟩,⟨3931,1571,3431,29,3183910,10926130051240⟩,⟨3931,1571,3442,29,3251321,11012698938375⟩,⟨3931,1571,3453,29,3316343,11099599685420⟩,⟨3931,1571,3464,29,3378987,11186830617045⟩,⟨3931,1571,3475,29,3438722,11274390023014⟩,⟨3931,1571,3485,29,3489438,11354273055096⟩,⟨3845,1606,3429,29,3558158,11376185141967⟩,⟨3845,1606,3441,29,3628078,11474376965886⟩,⟨3931,1571,3496,28,3698752,11604651514958⟩,⟨3700,1665,3357,29,3762395,11563637201131⟩,⟨3700,1665,3368,29,3837053,11656939202616⟩,⟨3700,1665,3381,29,3920807,11767637876704⟩,⟨3700,1665,3395,29,4007342,11887371484277⟩,⟨3700,1665,3386,28,4123901,12003856185247⟩,⟨3700,1665,3405,28,4252138,12170016070915⟩,⟨3700,1665,3426,28,4387533,12355032680899⟩,⟨3497,1747,3298,28,4535487,12338194798303⟩,⟨3497,1747,3322,28,4699146,12558602694508⟩,⟨3497,1747,3322,27,4908794,12802808979022⟩,⟨3313,1821,3218,27,5135648,12807692692610⟩,⟨3149,1888,3103,26,5349150,12796171679308⟩]) (by decide +kernel))

end Pine71.Credits
end PartP16FenceRocky3

section PartP16FenceRocky4
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy15at16 : Summit 16 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3968,1514,3364,30,2536074,9600272471958⟩,⟨3922,1532,3359,30,2696794,9772878852080⟩,⟨3968,1514,3402,29,2845740,9978888855199⟩,⟨3824,1528,3320,29,2987894,9553964826849⟩,⟨3878,1550,3369,29,3045234,10179261032781⟩,⟨3878,1550,3378,29,3099198,10246528285709⟩,⟨3878,1550,3388,29,3157309,10321525910746⟩,⟨3878,1550,3397,29,3207811,10389253488377⟩,⟨3878,1550,3406,29,3256277,10457197828499⟩,⟨3878,1550,3414,29,3297048,10517774087528⟩,⟨3878,1550,3421,29,3329579,10570917786308⟩,⟨3835,1567,3394,29,3373659,10581211781872⟩,⟨3704,1480,3266,27,3432735,8864467408429⟩,⟨3878,1550,3424,28,3490578,10739057883364⟩,⟨3878,1550,3434,28,3554373,10816232973461⟩,⟨3878,1550,3444,28,3615418,10893672261539⟩,⟨3878,1550,3454,28,3673568,10971374454411⟩,⟨3878,1550,3463,28,3722871,11041530123654⟩,⟨3751,1600,3377,28,3806723,11032215093207⟩,⟨3768,1593,3403,28,3892293,11147670791266⟩,⟨3647,1641,3328,28,3986457,11172617552043⟩,⟨3647,1641,3343,28,4087505,11296873041949⟩,⟨3647,1641,3359,28,4190295,11430234099021⟩,⟨3647,1641,3376,28,4295745,11572680082465⟩,⟨3647,1641,3369,27,4442528,11716022941416⟩,⟨3647,1641,3392,27,4600245,11912864017352⟩,⟨3445,1721,3267,27,4778296,11911324089870⟩,⟨3445,1721,3295,27,4973874,12161837589511⟩,⟨3262,1793,3162,26,5218703,12132311027583⟩,⟨3098,1858,3078,26,5492370,12119510664826⟩,⟨2950,1916,2202,0,5527455,12072302133307⟩]) (by decide +kernel))

theorem snowy15at17 : Summit 17 15 95000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨3962,1477,3348,29,2555873,9161501428072⟩,⟨3916,1495,3343,29,2724781,9333654801383⟩,⟨3869,1512,3334,29,2872683,9467745258806⟩,⟨3825,1530,3323,29,2997670,9599401600413⟩,⟨3481,1392,3034,26,3111230,6663835812953⟩,⟨3481,1392,3041,26,3155484,6701842847548⟩,⟨3869,1512,3372,28,3206326,9859507970509⟩,⟨3795,1518,3329,28,3282436,9622316118492⟩,⟨3825,1530,3360,28,3334166,9995988714045⟩,⟨3825,1530,3368,28,3384360,10054625409440⟩,⟨3825,1530,3376,28,3432767,10113428898399⟩,⟨3825,1530,3384,28,3479391,10172398593946⟩,⟨3825,1530,3392,28,3523755,10231533900401⟩,⟨3825,1530,3399,28,3559696,10283412671317⟩,⟨3739,1562,3341,28,3617904,10253609777934⟩,⟨3697,1578,3319,28,3677430,10285926667529⟩,⟨3697,1578,3329,28,3740060,10362452787271⟩,⟨3716,1571,3353,28,3798266,10458031540670⟩,⟨3596,1618,3274,28,3857638,10432733793016⟩,⟨3596,1618,3284,28,3924905,10511433648736⟩,⟨3596,1618,3294,28,3989261,10590400814031⟩,⟨3596,1618,3305,28,4057467,10677571384849⟩,⟨3596,1618,3293,27,4162868,10763788073381⟩,⟨3596,1618,3310,27,4285033,10900857638019⟩,⟨3596,1618,3329,27,4415212,11054951316635⟩,⟨3596,1618,3349,27,4547160,11218165807765⟩,⟨3393,1696,3219,27,4693003,11142948383894⟩,⟨3393,1696,3216,26,4889143,11342696762348⟩,⟨3393,1696,3245,26,5102817,11594738554639⟩,⟨3211,1766,3143,26,5340958,11573991700587⟩,⟨3049,1828,3029,25,5639611,11522613881714⟩,⟨2902,1885,2931,24,5705760,11509838987098⟩]) (by decide +kernel))

theorem snowy15at18 : Summit 18 15 135000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨5329,2034,4543,40,2656457,31825124818338⟩,⟨5257,2007,4507,39,2799016,30690081627316⟩,⟨5376,2150,4657,41,2923016,37205358924969⟩,⟨5376,2150,4684,41,3033216,37740885244422⟩,⟨5440,2126,4737,40,3137024,38340140360879⟩,⟨5376,2150,4713,40,3240334,38672975261739⟩,⟨5376,2150,4723,40,3283549,38875231567902⟩,⟨5376,2150,4733,40,3325810,39078007591734⟩,⟨5376,2150,4742,40,3362964,39260949167270⟩,⟨5376,2150,4751,40,3399023,39444361296986⟩,⟨5313,2124,4697,39,3459332,37829522753062⟩,⟨5376,2150,4753,39,3499865,39883842276137⟩,⟨5376,2150,4762,39,3541511,40069648882111⟩,⟨5376,2150,4772,39,3586563,40276590642583⟩,⟨5376,2150,4782,39,3630478,40484046614861⟩,⟨5376,2150,4792,39,3673117,40692015172258⟩,⟨5254,2195,4711,39,3728534,40605022617437⟩,⟨5254,2195,4723,39,3784170,40859706997895⟩,⟨5195,2217,4692,39,3845912,40979711877066⟩,⟨5222,2207,4726,39,3908990,41352675905112⟩,⟨5051,2272,4613,39,3967491,41197715690316⟩,⟨5051,2272,4627,39,4036933,41505438733896⟩,⟨5051,2272,4642,39,4108155,41836919959357⟩,⟨5051,2272,4658,39,4181192,42192680091057⟩,⟨5051,2272,4651,38,4276318,42560104520598⟩,⟨5051,2272,4672,38,4380240,43033011593252⟩,⟨5051,2272,4694,38,4486121,43530890528843⟩,⟨5051,2272,4692,37,4611777,44064251475246⟩,⟨4763,2380,4532,38,4735939,43663806805244⟩,⟨4763,2380,4532,37,4886893,44289862404404⟩,⟨4763,2380,4564,37,5050138,45057941977700⟩,⟨4504,2476,4378,36,5239504,44536420223070⟩,⟨4274,2563,4247,36,5440477,44035546385068⟩,⟨4274,2563,4258,35,5687872,45067233353448⟩,⟨4065,2641,4121,34,5884065,44649307977599⟩]) (by decide +kernel))

theorem snowy15at19 : Summit 19 15 135000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨5263,2007,4509,39,2787381,30724879003831⟩,⟨5221,2040,4507,39,2916059,31638035216141⟩,⟨5371,2099,4662,40,3030069,35975879365059⟩,⟨5308,2122,4639,40,3132030,36270953981999⟩,⟨5308,2122,4648,40,3169322,36444581021177⟩,⟨4594,1836,4028,34,3258390,20619204678294⟩,⟨4594,1836,4036,34,3298562,20720237751189⟩,⟨5308,2122,4666,39,3332794,37152171814508⟩,⟨5308,2122,4674,39,3369368,37309135067219⟩,⟨5308,2122,4682,39,3405164,37466424115238⟩,⟨5308,2122,4690,39,3440184,37624038241925⟩,⟨5308,2122,4698,39,3474429,37781976722960⟩,⟨5308,2122,4706,39,3507689,37940238826343⟩,⟨5246,2144,4667,39,3545245,37908672670657⟩,⟨5186,2166,4631,39,3583346,37924233024690⟩,⟨5186,2166,4640,39,3624402,38105889619919⟩,⟨5186,2166,4649,39,3664500,38287963006251⟩,⟨5127,2188,4614,39,3705093,38313533465361⟩,⟨5127,2188,4623,39,3745338,38498042963636⟩,⟨5127,2188,4632,39,3784689,38682971830664⟩,⟨5186,2166,4663,38,3837045,39004840350042⟩,⟨5153,2178,4650,38,3894071,39153967591235⟩,⟨5094,2199,4619,38,3958023,39234770718520⟩,⟨5094,2199,4633,38,4026041,39528407201624⟩,⟨4982,2241,4565,38,4092722,39537350165584⟩,⟨4982,2241,4580,38,4168603,39857388723950⟩,⟨4982,2241,4596,38,4247039,40200043711972⟩,⟨4982,2241,4613,38,4328222,40565552666098⟩,⟨4982,2241,4607,37,4433548,40962528279512⟩,⟨4982,2241,4629,37,4544534,41444085363458⟩,⟨4982,2241,4653,37,4662377,41972210786123⟩,⟨4695,2346,4465,37,4788000,41442942084029⟩,⟨4695,2346,4465,36,4943943,42058281110351⟩,⟨4695,2346,4497,36,5112924,42801151552143⟩,⟨4438,2440,4313,35,5312543,42305807306070⟩,⟨4209,2524,4183,35,5521412,41763804862757⟩,⟨4209,2524,4194,34,5777565,42775570106664⟩,⟨4001,2600,4058,33,6062370,42363737041900⟩]) (by decide +kernel))

theorem snowy15at20 : Summit 20 15 135000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨4961,1938,4273,37,2874436,25644610482377⟩,⟨5240,2095,4555,40,2980362,33838445909590⟩,⟨5155,2014,4479,38,3082384,30691505836269⟩,⟨5200,2079,4554,39,3184785,33640086539485⟩,⟨5240,2095,4603,39,3272113,35051700055623⟩,⟨5240,2095,4620,39,3342716,35371244541562⟩,⟨5167,2065,4552,38,3371499,33501557416780⟩,⟨5178,2117,4586,39,3396501,35426453782213⟩,⟨5106,2087,4519,38,3430995,33575892660701⟩,⟨5180,2071,4585,38,3477788,34294056979974⟩,⟨5240,2095,4636,38,3507967,36040807764122⟩,⟨5240,2095,4642,38,3536083,36155591109798⟩,⟨5240,2095,4648,38,3563597,36270553099361⟩,⟨5240,2095,4654,38,3590521,36385693434933⟩,⟨5178,2117,4614,38,3626923,36341971483940⟩,⟨5178,2117,4622,38,3663822,36497377530544⟩,⟨5178,2117,4630,38,3699846,36653103986044⟩,⟨5118,2138,4594,38,3741421,36644658092197⟩,⟨5059,2159,4559,38,3783289,36642354366352⟩,⟨5059,2159,4568,38,3827598,36820467194157⟩,⟨5059,2159,4578,38,3875518,37018850676762⟩,⟨5086,2150,4608,38,3918711,37318378990248⟩,⟨5027,2170,4574,38,3965289,37302443129870⟩,⟨4915,2211,4501,38,4005708,37167103728748⟩,⟨4915,2211,4510,38,4051114,37350088673218⟩,⟨5027,2170,4580,37,4121168,37878738383385⟩,⟨4915,2211,4512,37,4191410,37865764187636⟩,⟨4915,2211,4527,37,4270355,38176197160636⟩,⟨4915,2211,4544,37,4356806,38529398406072⟩,⟨4915,2211,4562,37,4445816,38904959432858⟩,⟨4915,2211,4556,36,4555064,39306802136040⟩,⟨4915,2211,4579,36,4675184,39795671742434⟩,⟨4629,2313,4392,36,4803541,39215798679892⟩,⟨4629,2313,4418,36,4941768,39787956821418⟩,⟨4629,2313,4419,35,5111983,40425220826723⟩,⟨4373,2404,4264,35,5293798,39863237112999⟩,⟨4373,2404,4270,34,5511373,40681716038756⟩,⟨4145,2486,4113,33,5767790,40209508926954⟩,⟨3939,2559,3977,32,6063020,39748054602200⟩,⟨3939,2559,4031,32,6240675,41051103839359⟩]) (by decide +kernel))

theorem snowy15at21 : Summit 21 15 135000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨5236,2047,4545,39,3025430,32513620455182⟩,⟨5173,2069,4521,39,3122222,32740024852592⟩,⟨5090,1989,4440,37,3200644,29620325587981⟩,⟨5090,1989,4457,37,3278782,29900208210406⟩,⟨5133,2053,4516,38,3319128,32484737247012⟩,⟨5173,2069,4552,38,3347102,33628254445899⟩,⟨5173,2069,4558,38,3374862,33737506235727⟩,⟨5173,2069,4564,38,3401967,33846934392601⟩,⟨5173,2069,4570,38,3428418,33956538659764⟩,⟨5112,2090,4537,38,3487529,34003545948446⟩,⟨5112,2090,4543,38,3514305,34114551577563⟩,⟨5112,2090,4548,38,3536153,34207192071019⟩,⟨5112,2090,4553,38,3557387,34299955844158⟩,⟨5041,2060,4485,37,3588727,32483762419222⟩,⟨5052,2111,4520,38,3608205,34340304739644⟩,⟨4825,2016,4320,36,3661305,28704007556170⟩,⟨4993,2131,4495,38,3693863,34488213414240⟩,⟨5112,2090,4566,37,3724361,34927176649154⟩,⟨5112,2090,4573,37,3759545,35059215411550⟩,⟨5112,2090,4580,37,3793795,35191494441305⟩,⟨5112,2090,4587,37,3827216,35324013233867⟩,⟨5052,2111,4550,37,3866916,35304968729357⟩,⟨4993,2131,4515,37,3911308,35278084456940⟩,⟨4993,2131,4524,37,3957713,35451224871367⟩,⟨4961,2143,4511,37,4012576,35585536713661⟩,⟨4961,2143,4522,37,4066322,35799757967627⟩,⟨4849,2182,4451,37,4117780,35655189928437⟩,⟨4849,2182,4462,37,4174922,35872373224615⟩,⟨4849,2182,4474,37,4235337,36109989502443⟩,⟨4849,2182,4487,37,4299025,36368214597105⟩,⟨4849,2182,4476,36,4384319,36630605023411⟩,⟨4849,2182,4494,36,4479445,36993814481628⟩,⟨4849,2182,4513,36,4576859,37378932538440⟩,⟨4849,2182,4534,36,4681785,37806638882403⟩,⟨4565,2281,4345,36,4789633,37106806599032⟩,⟨4565,2281,4340,35,4928017,37563522620533⟩,⟨4565,2281,4368,35,5080617,38161947754714⟩,⟨4310,2370,4181,34,5253433,37484597914446⟩,⟨4310,2370,4215,34,5450903,38232876151405⟩,⟨4083,2449,4055,33,5680518,37606271462564⟩,⟨4083,2449,4066,32,5958365,38577198238270⟩,⟨3879,2520,3933,31,6279994,38178803708347⟩,⟨3693,2585,3817,30,6418980,37854260507877⟩]) (by decide +kernel))

theorem snowy15at22 : Summit 22 15 135000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨5054,2020,4410,38,3097593,29699781044240⟩,⟨5054,2020,4426,38,3166128,29966296981472⟩,⟨4999,1997,4373,37,3198474,28744727100750⟩,⟨4956,1935,4339,36,3272641,26822803324169⟩,⟨4600,1838,4051,34,3335015,20957332229239⟩,⟨5054,2020,4448,37,3356423,30646504123505⟩,⟨5054,2020,4452,37,3375898,30714399968833⟩,⟨5054,2020,4462,37,3422964,30884468440823⟩,⟨5054,2020,4466,37,3441143,30952627192403⟩,⟨5054,2020,4470,37,3458934,31020860904391⟩,⟨5054,2020,4474,37,3476119,31089169506899⟩,⟨5054,2020,4481,37,3504648,31208889555020⟩,⟨4992,2040,4437,37,3519168,31038542194209⟩,⟨4992,2040,4440,37,3532545,31090302873038⟩,⟨4992,2040,4443,37,3545648,31142106133418⟩,⟨4992,2040,4446,37,3558458,31193951942525⟩,⟨4992,2040,4449,37,3570599,31245840267590⟩,⟨4992,2040,4451,37,3578484,31280456087947⟩,⟨4932,2060,4409,37,3589126,31133403216210⟩,⟨4932,2060,4411,37,3599117,31168210098937⟩,⟨4932,2060,4413,37,3608845,31203036060725⟩,⟨4932,2060,4415,37,3618295,31237881091219⟩,⟨4932,2060,4417,37,3627516,31272745180039⟩,⟨4932,2060,4419,37,3636458,31307628316778⟩,⟨4932,2060,4421,37,3645139,31342530491004⟩,⟨4932,2060,4423,37,3653558,31377451692258⟩,⟨4932,2060,4424,37,3657669,31394919424720⟩,⟨4932,2060,4426,37,3665057,31429869146850⟩,⟨4711,1967,4222,35,3687424,26156395652725⟩,⟨4896,2073,4405,37,3698601,31439239399076⟩,⟨4839,2048,4344,36,3717177,30010641346447⟩,⟨5028,2028,4487,36,3730788,31906642017473⟩,⟨4848,1970,4335,35,3748251,28011968640933⟩,⟨4848,1970,4339,35,3769092,28075492991255⟩,⟨4968,2034,4453,36,3794362,31490397089560⟩,⟨4402,1810,3953,32,3820278,19615528760129⟩,⟨4503,1870,4054,33,3848151,21966081921422⟩,⟨4602,1931,4155,34,3879479,24544947387507⟩,⟨4902,2071,4427,36,3913870,32150210701654⟩,⟨4875,2080,4414,36,3951980,32187324143144⟩,⟨4900,2071,4441,36,3994811,32400325532013⟩,⟨4900,2071,4450,36,4040053,32561808239519⟩,⟨4842,2090,4416,36,4086224,32524331454216⟩,⟨4786,2109,4384,36,4132280,32513057207487⟩,⟨4731,2128,4353,36,4178992,32509470249855⟩,⟨4731,2128,4363,36,4231662,32693410573965⟩,⟨4731,2128,4374,36,4287942,32896296934689⟩,⟨4731,2128,4361,35,4361894,33104377611641⟩,⟨4731,2128,4376,35,4446021,33385127681386⟩,⟨4731,2128,4393,35,4537970,33704601109609⟩,⟨4731,2128,4412,35,4637716,34063269859279⟩,⟨4731,2128,4432,35,4740012,34442637061194⟩,⟨4447,2223,4215,34,4863886,33653988531699⟩,⟨4447,2223,4239,34,5002329,34127702870315⟩,⟨4447,2223,4267,34,5158437,34683791474036⟩,⟨4195,2307,4081,33,5335454,33937735762096⟩,⟨4195,2307,4115,33,5535759,34633820866822⟩,⟨3971,2382,3956,32,5769378,33973107988094⟩,⟨3971,2382,3967,31,6059938,34877778166471⟩,⟨3770,2449,3835,30,6388441,34432727724773⟩,⟨3588,2510,3722,29,6597285,34111491984832⟩]) (by decide +kernel))

theorem snowy15at23 : Summit 23 15 175000000000000000 :=
  Summit.grid (Biv.tight_grid_sound (xs:=[⟨6378,2492,5574,47,3188115,73091887534534⟩,⟨6210,2482,5461,46,3301609,69501702904322⟩,⟨6219,2542,5498,47,3335129,73358799057834⟩,⟨6015,2404,5297,44,3371944,61674606283742⟩,⟨6015,2404,5310,44,3424335,62048486908414⟩,⟨6273,2508,5554,46,3476458,73928860445859⟩,⟨6273,2508,5561,46,3500851,74158356638012⟩,⟨6298,2518,5583,46,3511437,75466509035159⟩,⟨6298,2518,5586,46,3521574,75566427842657⟩,⟨6219,2542,5530,46,3534471,75065049522096⟩,⟨6219,2542,5534,46,3550166,75198899234950⟩,⟨6219,2542,5538,46,3565571,75332867308612⟩,⟨6219,2542,5542,46,3580688,75466953653226⟩,⟨6219,2542,5546,46,3595516,75601158178552⟩,⟨6219,2542,5550,46,3610056,75735480793966⟩,⟨6143,2566,5497,46,3625486,75307254548517⟩,⟨6143,2566,5501,46,3641763,75442261276442⟩,⟨6143,2566,5505,46,3657762,75577396263667⟩,⟨6143,2566,5509,46,3672653,75713045035499⟩,⟨6143,2566,5513,46,3687286,75848813041090⟩,⟨6143,2566,5517,46,3701663,75984700180132⟩,⟨6143,2566,5521,46,3715704,76120706351901⟩,⟨6057,2530,5443,45,3746188,72156317254898⟩,⟨6195,2532,5553,45,3783282,75946810545951⟩,⟨6195,2532,5562,45,3819226,76249611598716⟩,⟨6095,2545,5497,45,3857418,74798572431071⟩,⟨6143,2566,5539,45,3882703,77467484415065⟩,⟨6143,2566,5545,45,3907548,77674115104220⟩,⟨6067,2589,5495,45,3934393,77284124157262⟩,⟨6067,2589,5502,45,3964241,77526527756316⟩,⟨6027,2602,5480,45,3995877,77512814523991⟩,⟨6101,2579,5543,45,4027409,78367215685522⟩,⟨6027,2602,5497,45,4064747,78107250070320⟩,⟨6027,2602,5506,45,4100225,78422822039179⟩,⟨6027,2602,5515,45,4135095,78738995033897⟩,⟨5979,2581,5469,44,4199512,76677588835534⟩,⟨6027,2602,5517,44,4251999,79636956560813⟩,⟨5884,2646,5425,44,4311046,78948962419337⟩,⟨5884,2646,5439,44,4372454,79451226525798⟩,⟨5884,2646,5455,44,4439930,80028514737568⟩,⟨5884,2646,5472,44,4510133,80643962450311⟩,⟨5884,2646,5464,43,4593700,81278278093682⟩,⟨5884,2646,5485,43,4686185,82047526313812⟩,⟨5884,2646,5508,43,4785041,82893732423578⟩,⟨5521,2759,5263,43,4883810,80407792043078⟩,⟨5521,2759,5260,42,5005663,81330104195203⟩,⟨5521,2759,5289,42,5138851,82434488580813⟩,⟨5521,2759,5321,42,5282214,83660172240706⟩,⟨5200,2859,5088,41,5444967,81321298259472⟩,⟨5200,2859,5096,40,5641276,82834539139852⟩,⟨4914,2947,4897,39,5861462,80667845003292⟩,⟨4914,2947,4913,38,6122965,82633782328549⟩,⟨4659,3027,4747,37,6417201,81014179921830⟩,⟨4659,3027,4773,36,6762043,83566309260743⟩,⟨4428,3098,3299,0,6775590,82108407312938⟩]) (by decide +kernel))

theorem snowy15at29 : Summit 29 15 178671000000000000 :=
  Summit.plain (x:=⟨29,29,1120,1120,9973365986,1,1⟩) (by decide +kernel)

theorem snowy15at30 : Summit 30 15 136791000000000000 :=
  Summit.plain (x:=⟨30,30,1160,1160,8774484612,1,1⟩) (by decide +kernel)

theorem snowy15at31 : Summit 31 15 112154000000000000 :=
  Summit.plain (x:=⟨31,31,1200,1200,8079754932,1,1⟩) (by decide +kernel)

theorem snowy15at32 : Summit 32 15 50598000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨32,32,1240,1240,10765536263,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy15at33 : Summit 33 15 44481000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨33,33,1280,1280,10255413700,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy15at34 : Summit 34 15 39969000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨34,34,1320,1320,9872834563,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy15at35 : Summit 35 15 36515000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨35,35,1360,1360,9579797145,1,1⟩,rfl,rfl,by decide +kernel⟩

theorem snowy15at36 : Summit 36 15 33797000000000000 :=
  Summit.cheap ⟨by decide,by decide +kernel,⟨36,36,1400,1400,9352638974,1,1⟩,rfl,rfl,by decide +kernel⟩

end Pine71.Credits
end PartP16FenceRocky4

section PartP16FenceRocky5
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy15at24 : Summit 24 15 210000000000000000 :=
  Summit.ridge (Biv.rocks (i:=3171360) (j:=4343359)
    (xs:=[]) (ys:=[⟨6559,3101,6119,51,4370952,136175970196296⟩,⟨6555,3099,6124,51,4402625,136270793920776⟩,⟨6549,3097,6104,50,4447930,136355213484308⟩,⟨6541,3093,6111,50,4501236,136378637835327⟩,⟨6547,3096,6131,50,4563561,137752920293375⟩,⟨6537,3091,6141,50,4629627,137848093175681⟩,⟨6525,3085,6125,49,4709407,137854401074937⟩,⟨6513,3080,6139,49,4798243,138165267736780⟩,⟨6495,3130,6150,49,4893187,143362540397756⟩,⟨6353,3175,6072,49,4994334,142837655736491⟩,⟨6353,3175,6072,48,5113518,144466955645763⟩,⟨6353,3175,6105,48,5243932,146406144683649⟩,⟨5974,3285,5830,47,5383143,141187830485626⟩,⟨5974,3285,5837,46,5547523,143417066172322⟩,⟨5639,3382,5601,45,5727878,138556023648053⟩,⟨5639,3382,5615,44,5941527,141361161262180⟩,⟨5339,3469,5465,42,6583534,142458500028338⟩,⟨5069,3547,5259,40,6904086,139027465641491⟩,⟨5069,3547,5294,39,6953895,143677887436645⟩])
    (zs:=[
    [⟨6590,2689,5877,50,779,3495752,93974664330707⟩,⟨7122,2948,6396,54,860,3645273,134139350745733⟩,⟨6476,2730,5845,49,791,3759020,96199707251914⟩,⟨6948,3000,6313,53,934,3869509,135296237564955⟩,⟨6921,3010,6312,53,934,3933461,136105763813362⟩,⟨6556,2820,5972,49,820,4005419,108098572859392⟩,⟨6456,2829,5920,49,849,4085870,106388925178519⟩,⟨6867,3020,6320,52,872,4174646,138624928266978⟩,⟨6781,3051,6285,52,947,4273173,139402243213869⟩,⟨6729,3061,6249,51,884,4343359,139644695753253⟩],
    [⟨6540,2698,5842,50,779,3503079,93184442842845⟩,⟨7122,2948,6399,54,860,3655179,134303417769260⟩,⟨6451,2730,5830,49,819,3771855,95575761791365⟩,⟨6948,3000,6303,53,935,3835866,134782107153667⟩,⟨6921,3010,6304,53,934,3906547,135693485526747⟩,⟨6556,2820,5966,49,878,3983585,107809246168156⟩,⟨6367,2769,5826,48,831,4067783,98945511107633⟩,⟨6867,3020,6316,52,872,4160931,138420332384048⟩,⟨6781,3051,6282,52,947,4262886,139253940510758⟩,⟨6781,3051,6288,51,915,4343359,140910990430042⟩],
    [⟨6591,2698,5879,50,779,3500242,94670677296982⟩,⟨7122,2948,6398,54,860,3651877,134260774884669⟩,⟨6451,2730,5829,49,819,3768216,95542678733346⟩,⟨6957,2988,6308,53,922,3830249,134020777494693⟩,⟨6921,3010,6301,53,966,3896455,135525990258254⟩,⟨6953,2988,6324,52,891,3969823,136020243426110⟩,⟨6415,2760,5857,48,860,4050799,99624217730444⟩,⟨6921,3010,6350,52,903,4140292,139375745051480⟩,⟨6807,3041,6294,52,947,4237963,139041707306309⟩,⟨6781,3051,6281,51,915,4343359,140539848807942⟩],
    [⟨6641,2689,5916,50,835,3500047,95535267697167⟩,⟨7122,2948,6397,54,890,3648575,134204342573548⟩,⟨6642,2780,5990,50,808,3761296,105036794230766⟩,⟨7013,2978,6347,53,921,3821835,135230364195806⟩,⟨6921,3010,6299,53,966,3889726,135434645041810⟩,⟨6391,2769,5816,48,860,3964567,98544613793485⟩,⟨6531,2820,5965,49,820,4047365,107797490751106⟩,⟨6921,3010,6349,52,903,4136863,139333419494818⟩,⟨6833,3030,6312,52,915,4233614,139079801946362⟩,⟨6833,3030,6318,51,884,4338508,140711728693351⟩,⟨6729,3061,6249,51,947,4343359,139638249799967⟩],
    [⟨6761,2748,6025,51,796,3500679,103427996507561⟩,⟨7094,2958,6367,54,922,3618034,133510429299245⟩,⟨6476,2730,5837,49,847,3729909,95881056731011⟩,⟨7013,2978,6338,53,921,3791557,134770594417135⟩,⟨6948,3000,6310,53,935,3859416,135188752866503⟩,⟨6348,2721,5776,48,791,3934355,93628407750659⟩,⟨6556,2820,5975,49,878,4016335,108237707312601⟩,⟨6921,2990,6340,52,903,4106003,137040413107329⟩,⟨6921,3010,6357,52,903,4164295,139777246739416⟩,⟨6757,3000,6232,51,872,4234752,133338095137059⟩,⟨6833,3029,6312,51,884,4317531,140303319481919⟩,⟨6729,3061,6249,51,947,4343359,139653300146915⟩],
    [⟨6787,2748,6046,51,824,3506734,104324943555030⟩,⟨7094,2958,6370,54,922,3627940,133676472443670⟩,⟨6476,2730,5835,49,847,3722631,95808215080178⟩,⟨7067,2968,6385,53,891,3815043,136402713592194⟩,⟨6450,2712,5834,48,819,3869009,95380929404100⟩,⟨6903,2948,6276,52,921,3932291,129993371246371⟩,⟨6531,2829,5953,49,878,4003698,107932054018229⟩,⟨6948,2990,6353,52,872,4081968,137777936964103⟩,⟨6921,3010,6358,52,903,4167724,139843124870282⟩,⟨6401,2819,5904,48,820,4263930,105980364914131⟩,⟨6833,3030,6326,51,884,4343359,141173048359669⟩],
    [⟨6787,2748,6045,51,881,3503237,104271358468302⟩,⟨7094,2958,6368,54,983,3621336,133556003172346⟩,⟨6501,2730,5851,49,848,3713435,96474611955734⟩,⟨7067,2968,6370,53,922,3764579,135612078289274⟩,⟨7013,2978,6347,53,921,3821835,135265200145414⟩,⟨6561,2770,5943,49,808,3886407,103175600943937⟩,⟨6984,2988,6343,52,921,3956197,137075408869488⟩,⟨6531,2829,5961,49,878,4032809,108299203959807⟩,⟨6948,2990,6363,52,872,4116257,138322825544932⟩,⟨6921,3010,6359,52,903,4171153,139909090508133⟩,⟨6809,2990,6272,51,903,4239868,134602172915690⟩,⟨6833,3029,6313,51,884,4321028,140381294005903⟩,⟨6781,3051,6288,51,915,4343359,140978209023084⟩],
    [⟨6735,2757,6007,51,910,3505114,103290484650446⟩,⟨7094,2958,6369,54,983,3624638,133620435982126⟩,⟨6641,2780,5977,50,924,3717579,104465678700844⟩,⟨7067,2968,6372,53,952,3771308,135714868133061⟩,⟨7013,2978,6350,53,922,3831928,135433884677636⟩,⟨6450,2712,5842,48,819,3898726,95717428865200⟩,⟨6985,2988,6348,52,860,3970801,137379729827589⟩,⟨6531,2829,5966,49,878,4051004,108532669344703⟩,⟨6506,2829,5962,49,849,4103867,108351443884576⟩,⟨6921,3010,6358,52,903,4167724,139866862454026⟩,⟨6809,2990,6273,51,872,4243364,134681783740153⟩,⟨6839,3030,6320,51,872,4329955,140878700963794⟩,⟨6781,3051,6288,51,915,4343359,140991772719139⟩],
    [⟨6733,2758,6005,51,911,3503303,103285823094116⟩,⟨7094,2958,6368,54,1045,3621336,133553525008858⟩,⟨6501,2730,5851,49,904,3713435,96472541985209⟩,⟨7067,2968,6370,53,953,3764579,135621558185139⟩,⟨7067,2968,6387,53,952,3821771,136514649743966⟩,⟨6540,2779,5927,49,808,3884817,103153237182372⟩,⟨7012,2978,6363,52,860,3953624,137296866125304⟩,⟨6606,2820,6016,49,820,4030692,110158715058618⟩,⟨6556,2820,5993,49,878,4081835,109079927222119⟩,⟨6921,3010,6351,52,903,4143721,139500118823169⟩,⟨6292,2759,5787,47,803,4218221,97602763966714⟩,⟨6813,2990,6284,51,872,4271458,135276876075382⟩,⟨6807,3041,6299,51,884,4339447,140725024826433⟩,⟨6781,3051,6288,51,884,4343359,141020367598119⟩],
    [⟨7134,2923,6362,54,1079,3503643,130254941935960⟩,⟨7094,2958,6369,54,1034,3624638,133625660587986⟩,⟨6692,2780,6015,50,924,3718308,106148700555138⟩,⟨7067,2968,6372,53,983,3771308,135726277400548⟩,⟨7013,2978,6349,53,983,3828563,135380141277061⟩,⟨6401,2721,5804,48,904,3892461,94774355327769⟩,⟨7011,2978,6357,52,921,3935591,136965743074800⟩,⟨6957,2998,6333,52,860,3990519,137486963280337⟩,⟨6975,2990,6365,52,903,4054504,138465886319363⟩,⟨6919,3000,6337,52,872,4100798,137855796316872⟩,⟨6921,3010,6356,52,903,4160866,139782458321318⟩,⟨6809,2990,6270,51,872,4232875,134546390594203⟩,⟨6813,3010,6288,51,872,4285443,137311414069831⟩,⟨6807,3041,6303,51,884,4343359,140956831877396⟩],
    [⟨7109,2933,6344,54,1139,3505384,130177242981631⟩,⟨7067,2968,6349,54,1127,3624669,133420354189268⟩,⟨6642,2789,5969,50,1000,3686408,104781479572457⟩,⟨7067,2948,6366,53,1033,3751122,133630232826251⟩,⟨7067,2968,6378,53,1014,3791493,136041715225936⟩,⟨6501,2712,5864,48,904,3840051,96624383609139⟩,⟨6591,2770,5968,49,896,3896477,104264612580733⟩,⟨7011,2978,6364,52,860,3959594,137368948483424⟩,⟨6948,3000,6330,52,997,4003102,137459754980103⟩,⟨6975,2990,6366,52,935,4057933,138519133617660⟩,⟨6948,3000,6365,52,872,4123115,139389398875331⟩,⟨6480,2810,5938,48,820,4172749,106894115527384⟩,⟨6840,2990,6294,51,872,4236463,135846855577662⟩,⟨6813,3010,6296,51,841,4313412,137763890081497⟩,⟨6807,3040,6307,51,884,4343359,141096468489348⟩],
    [⟨7163,2933,6381,54,1139,3495416,132096747057909⟩,⟨7067,2968,6345,54,1218,3611461,133186359205227⟩,⟨6667,2789,5992,50,1087,3702358,105767944987915⟩,⟨7094,2958,6387,53,1096,3754455,135612011787508⟩,⟨7067,2968,6384,53,1034,3811679,136363288134206⟩,⟨6641,2770,5999,49,984,3874446,105604344406258⟩,⟨7012,2968,6352,52,983,3915905,135801515207806⟩,⟨6984,2988,6346,52,983,3966484,137271431744743⟩,⟨6948,3000,6337,52,997,4027105,137848662847736⟩,⟨6948,3000,6350,52,935,4071681,138570638935433⟩,⟨6948,3000,6367,52,934,4129973,139486797875204⟩,⟨6455,2819,5927,48,820,4200710,107080398272534⟩,⟨6405,2820,5904,48,820,4252918,106109353476038⟩,⟨6867,3020,6338,51,810,4320339,141020450194298⟩,⟨6807,3041,6307,51,821,4343359,141221989016716⟩],
    [⟨7067,2968,6312,54,1364,3502497,131433769129771⟩,⟨6591,2751,5922,50,1194,3653584,100000570402870⟩,⟨6693,2789,6019,50,1116,3729930,106959447908945⟩,⟨7067,2968,6373,53,1157,3774672,135747456916485⟩,⟨6475,2721,5841,48,1064,3826189,96274176092034⟩,⟨6451,2721,5839,48,951,3884829,96223162204982⟩,⟨7012,2968,6355,52,1044,3926192,135949542762810⟩,⟨6984,2988,6349,52,983,3976771,137444989785075⟩,⟨6948,3000,6334,52,997,4016818,137703442866500⟩,⟨6948,3000,6349,52,997,4068252,138506787649898⟩,⟨6948,3000,6361,52,872,4109400,139194897462464⟩,⟨6366,2758,5828,47,803,4165713,99308804073987⟩,⟨6316,2760,5803,47,803,4211445,98382093348324⟩,⟨6814,3000,6285,51,872,4272363,136277485750212⟩,⟨6813,3040,6298,51,872,4320405,140634867630326⟩,⟨6833,3030,6326,51,788,4343359,141283992098190⟩],
    [⟨5719,2374,5137,43,1115,3678546,56190314211911⟩,⟨7067,2958,6364,53,1280,3744394,134346648128654⟩,⟨6501,2721,5857,48,1177,3814048,96904072049594⟩,⟨6501,2721,5869,48,1064,3858624,97437577559373⟩,⟨6592,2780,5973,49,1087,3911975,105189991617516⟩,⟨7013,2978,6363,52,1095,3951082,137271127823477⟩,⟨6975,2990,6350,52,1017,4003070,137676915161884⟩,⟨6948,3000,6342,52,1059,4044250,138123725403911⟩,⟨6948,3000,6353,52,997,4081968,138736429791166⟩,⟨6951,2978,6342,51,860,4116681,137409663045999⟩,⟨6951,2978,6356,51,860,4165627,138155904357535⟩,⟨6367,2750,5840,47,747,4208426,99256836626306⟩,⟨6893,2980,6342,51,747,4266958,137583717400630⟩,⟨6867,3020,6337,51,747,4316842,140997389998434⟩,⟨6833,3030,6326,51,726,4343359,141305050196614⟩],
    [⟨6551,2721,5890,49,1354,3720514,97365305357788⟩,⟨7067,2968,6378,53,1333,3791493,135963913156089⟩,⟨6501,2721,5871,48,1170,3866054,97493374942687⟩,⟨7012,2968,6351,52,1250,3912476,135679398952602⟩,⟨7013,2978,6362,52,1218,3947654,137179531718109⟩,⟨6984,2988,6354,52,1157,3993915,137674989018303⟩,⟨6948,3000,6338,52,1048,4030534,137931049684402⟩,⟨6921,3010,6328,52,1079,4064856,138272201364065⟩,⟨6953,2988,6338,51,982,4097514,138089419658937⟩,⟨6951,2978,6350,51,860,4144650,137845969795223⟩,⟨6505,2810,5960,48,762,4185649,107925676163465⟩,⟨6919,2980,6354,51,747,4241546,138247052701458⟩,⟨6921,3010,6369,51,684,4288807,141864264499340⟩,⟨6867,3020,6347,51,564,4343359,141573382008557⟩],
    [⟨6667,2789,5970,50,1387,3623904,104763950104615⟩,⟨7039,2968,6369,53,1476,3831025,135425286981013⟩,⟨6566,2789,5948,49,1310,3891118,104699888848139⟩,⟨7012,2978,6357,52,1271,3933050,136909494872440⟩,⟨6975,2990,6345,52,1320,3985925,137311168561149⟩,⟨6948,3000,6337,52,1298,4027105,137784701376201⟩,⟨6921,3010,6327,52,1048,4061427,138247185579932⟩,⟨6957,2988,6340,51,1219,4094143,138118921781894⟩,⟨6556,2819,5986,48,1103,4141832,109724716063508⟩,⟨6506,2820,5960,48,1103,4182896,108610860405802⟩,⟨6893,2979,6334,51,0,4238988,137105012581192⟩,⟨6921,3010,6368,51,0,4285311,141832692654504⟩,⟨6867,3020,6346,51,0,4343359,141530274405446⟩]]) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

end Pine71.Credits
end PartP16FenceRocky5

section PartP16FenceRocky6
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy15at25 : Summit 25 15 210000000000000000 :=
  Summit.ridge (Biv.rocks (i:=3303500) (j:=3929499)
    (xs:=[]) (ys:=[⟨6771,2864,6134,50,3943002,118231237062541⟩,⟨6674,2822,6043,49,3959647,111658807394714⟩,⟨6671,2821,6046,49,3980538,111716179632771⟩,⟨6685,2887,6085,50,3996235,117724110984074⟩,⟨6685,2887,6089,50,4012091,117914677969088⟩,⟨6685,2887,6094,50,4031419,118153096637075⟩,⟨6685,2887,6099,50,4050348,118391748359703⟩,⟨6750,2855,6129,49,4074027,118332005306937⟩,⟨6745,2853,6132,49,4100946,118308385808318⟩,⟨6741,2851,6137,49,4131685,118379712794222⟩,⟨6736,2849,6141,49,4160403,118402951556057⟩,⟨6745,2853,6156,49,4193354,119449194852631⟩,⟨6740,2850,6161,49,4224105,119436684919592⟩,⟨6685,2887,6129,49,4260070,120960847004830⟩,⟨6685,2887,6139,49,4297588,121447125146085⟩,⟨6518,2933,6026,49,4335210,119646859723776⟩,⟨6518,2933,6037,49,4378029,120185056045285⟩,⟨6518,2933,6049,49,4423765,120773463714316⟩,⟨6518,2933,6037,48,4483545,121409267545952⟩,⟨6518,2933,6053,48,4547248,122204327650120⟩,⟨6518,2933,6070,48,4613451,123051672716647⟩,⟨6518,2933,6089,48,4686013,124001853302674⟩,⟨6518,2933,6082,47,4768838,124980702717504⟩,⟨6518,2933,6104,47,4857267,126093789605930⟩,⟨6317,2987,5979,47,4954566,124209584242989⟩,⟨6096,3048,5814,46,5065334,122017751785534⟩,⟨6096,3048,5843,46,5186677,123523022690032⟩,⟨6096,3048,5875,46,5317563,125192860206652⟩,⟨5726,3148,5605,45,5458408,120081861710719⟩,⟨5726,3148,5610,44,5624853,121952573777077⟩,⟨5398,3238,5413,42,6133660,121021940727848⟩,⟨5105,3317,5236,39,6856647,122008076269120⟩,⟨4843,3389,5038,37,7132200,119224881558739⟩])
    (zs:=[
    [⟨6465,2675,5805,49,778,3643129,90945988588018⟩,⟨6343,2675,5736,48,778,3799532,89017129497189⟩,⟨6657,2895,6067,51,899,3916981,116247160434544⟩,⟨6709,2874,6091,50,897,3929499,116781017344584⟩],
    [⟨6352,2618,5701,48,761,3644741,84124857972192⟩,⟨6392,2666,5764,48,805,3768650,89516756044845⟩,⟨6657,2895,6058,51,929,3885515,115816391952116⟩,⟨6695,2875,6080,50,887,3929499,116350614429302⟩],
    [⟨6441,2675,5780,49,778,3616879,89989666946091⟩,⟨6231,2618,5621,47,761,3759964,81919487427455⟩,⟨6749,2865,6122,51,887,3870900,116549216102576⟩,⟨6695,2865,6080,50,887,3929499,115566793342011⟩],
    [⟨6491,2675,5823,49,778,3638514,91669982748416⟩,⟨6416,2666,5780,48,778,3762015,90161489283302⟩,⟨6749,2865,6118,51,887,3856915,116372070345914⟩,⟨6691,2837,6077,50,857,3929499,113242618288929⟩],
    [⟨6491,2675,5825,49,778,3645791,91753929965942⟩,⟨6256,2618,5642,47,761,3769345,82695921588179⟩,⟨6749,2865,6121,51,887,3867404,116522625736384⟩,⟨6695,2847,6080,50,887,3929499,114164105331866⟩],
    [⟨6828,2846,6136,52,828,3642826,114852947829909⟩,⟨6392,2666,5763,48,835,3764935,89496631807040⟩,⟨6801,2856,6148,51,888,3827070,117106354843048⟩,⟨6695,2827,6066,50,828,3892251,111989283883037⟩,⟨6695,2875,6080,50,887,3929499,116390664330310⟩],
    [⟨6828,2846,6136,52,947,3642826,114815973446739⟩,⟨6256,2618,5630,47,870,3723820,82241937293109⟩,⟨6801,2856,6141,51,917,3802597,116776371225251⟩,⟨6687,2827,6057,50,828,3881299,111585856101642⟩,⟨6695,2856,6080,50,887,3929499,114893794202827⟩],
    [⟨6827,2847,6135,52,947,3641938,114858842058017⟩,⟨6256,2618,5630,47,870,3723820,82249956769016⟩,⟨6775,2856,6122,51,947,3803535,115875091676727⟩,⟨6722,2826,6084,50,828,3885085,112758857777294⟩,⟨6695,2856,6080,50,916,3929499,114892046126517⟩],
    [⟨6801,2856,6116,52,994,3642858,114661419874737⟩,⟨6280,2618,5648,47,924,3724631,82898465529952⟩,⟨6801,2856,6142,51,947,3806093,116832795095118⟩,⟨6342,2656,5737,47,778,3887960,88671042237542⟩,⟨6747,2866,6119,50,947,3929499,117541886239447⟩],
    [⟨6801,2856,6117,52,1053,3646287,114696973913822⟩,⟨6828,2837,6140,51,994,3729144,115234162758598⟩,⟨6801,2856,6143,51,977,3809589,116879794668729⟩,⟨6749,2826,6096,50,950,3856523,113295259865396⟩,⟨6721,2828,6090,50,947,3909125,113167201180459⟩,⟨6695,2884,6080,50,947,3929499,117126791261340⟩],
    [⟨6801,2856,6115,52,1084,3639429,114608126646246⟩,⟨6304,2618,5665,47,1024,3721649,83508650739730⟩,⟨6801,2856,6131,51,1053,3767635,116301307103220⟩,⟨6801,2856,6146,51,1023,3820077,117015460692079⟩,⟨6749,2826,6102,50,933,3877920,113586392856129⟩,⟨6801,2856,6158,50,947,3929499,118622650146406⟩],
    [⟨5475,2259,4904,41,878,3635328,46421847561203⟩,⟨6304,2618,5674,47,1078,3755792,83828581667858⟩,⟨6801,2856,6146,51,1083,3820077,117005878730719⟩,⟨6695,2836,6065,50,1055,3888685,112621209125273⟩,⟨6749,2865,6120,50,994,3929499,117527745679718⟩],
    [⟨6232,2627,5587,47,1309,3628165,81141470885178⟩,⟨6392,2684,5758,48,1178,3746362,90431928649678⟩,⟨6801,2856,6143,51,1172,3809589,116843635773477⟩,⟨6774,2827,6120,50,1113,3876039,114461776681228⟩,⟨6799,2856,6150,50,1113,3916952,118205792065595⟩,⟨6749,2865,6120,50,1053,3929499,117519533258319⟩],
    [⟨6801,2856,6138,51,1422,3792108,116507337182135⟩,⟨6184,2618,5590,46,1133,3857556,81518964220763⟩,⟨6748,2837,6115,50,1174,3926922,115006286872137⟩,⟨6749,2865,6120,50,1113,3929499,117511378293263⟩],
    [⟨6801,2856,6127,51,1391,3753650,116036300408773⟩,⟨6313,2675,5709,47,1331,3863269,88708874299446⟩,⟨6695,2847,6080,50,1283,3929499,114125195592478⟩],
    [⟨6749,2865,6088,51,1420,3752030,114916433449527⟩,⟨6313,2675,5730,47,1330,3929499,89535069774329⟩]]) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

end Pine71.Credits
end PartP16FenceRocky6

section PartP16FenceRocky8
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy15at27 : Summit 27 15 210000000000000000 :=
  Summit.ridge (Biv.rocks (i:=3567780) (j:=4115779)
    (xs:=[]) (ys:=[⟨6209,2624,5653,45,4126414,85165782564492⟩,⟨6209,2624,5656,45,4140667,85276951760424⟩,⟨6209,2624,5659,45,4154191,85388191572053⟩,⟨6126,2644,5601,45,4169439,84492171740235⟩,⟨6126,2644,5605,45,4186864,84641168007455⟩,⟨6209,2624,5671,45,4205140,85833856204604⟩,⟨6126,2644,5614,45,4224513,84976871653802⟩,⟨6212,2682,5683,45,4249666,90126820101473⟩,⟨6212,2682,5689,45,4277893,90361261839391⟩,⟨6212,2682,5696,45,4308629,90635793756949⟩,⟨6212,2682,5704,45,4342764,90950029887880⟩,⟨6212,2682,5712,45,4376113,91264782914103⟩,⟨6131,2702,5661,45,4413054,90583029861462⟩,⟨6131,2702,5670,45,4450376,90938408644945⟩,⟨5979,2689,5546,44,4513477,86173706018467⟩,⟨5967,2684,5549,44,4564086,85961597722668⟩,⟨6051,2722,5624,44,4622143,91446015887153⟩,⟨6051,2722,5639,44,4688472,92046805441974⟩,⟨6051,2722,5655,44,4757389,92689644588802⟩,⟨6051,2722,5673,44,4832330,93417292117626⟩,⟨6051,2722,5664,43,4916998,94163552586181⟩,⟨5824,2777,5517,43,5011885,91815851275822⟩,⟨5782,2786,5509,43,5112576,92065222068680⟩,⟨5642,2821,5402,42,5233290,91058002917584⟩,⟨5642,2821,5431,42,5366642,92262787288527⟩,⟨5642,2821,5432,41,5517995,93580702544326⟩,⟨5287,2906,5174,40,5690792,89162570883245⟩,⟨5287,2906,5214,40,5883700,90867773381585⟩,⟨4974,2983,4959,38,6109564,86986302872379⟩,⟨4694,3050,4812,36,6807795,86924126442294⟩,⟨4445,3111,4684,33,7488810,89061926313168⟩])
    (zs:=[
    [⟨5058,2124,4590,38,615,3898745,36062892058719⟩,⟨6207,2680,5672,47,835,4020919,87643218522725⟩,⟨6135,2652,5624,46,806,4115779,84868307362811⟩],
    [⟨5859,2451,5287,44,758,3783159,63632808807131⟩,⟨6275,2664,5699,47,769,3932168,87700240378340⟩,⟨5900,2535,5389,44,784,4073372,71249746657955⟩,⟨6183,2689,5659,46,863,4115779,88573445230907⟩],
    [⟨5859,2451,5287,44,808,3783159,63622673013472⟩,⟨6275,2664,5699,47,824,3932168,87685903527630⟩,⟨5819,2474,5299,43,742,4044893,65822244851314⟩,⟨6183,2671,5659,46,835,4115779,87424622446384⟩],
    [⟨6221,2620,5619,47,868,3780491,81950035167509⟩,⟨6275,2664,5698,47,824,3928375,87655169952713⟩,⟨5819,2474,5298,43,767,4040747,65789387416384⟩,⟨6183,2661,5659,46,834,4115779,86786069250029⟩],
    [⟨6269,2620,5655,47,841,3782114,83284260935846⟩,⟨6275,2664,5699,47,824,3932168,87700286214916⟩,⟨5819,2474,5299,43,767,4044893,65825526094043⟩,⟨6183,2661,5659,46,834,4115779,86793755621939⟩],
    [⟨5820,2458,5258,44,861,3782764,63107213033078⟩,⟨6275,2664,5699,47,824,3932168,87707514549568⟩,⟨5820,2474,5300,43,767,4045967,65862003754369⟩,⟨6183,2671,5659,46,864,4115779,87437310254713⟩],
    [⟨6293,2620,5673,47,922,3782925,83935833967713⟩,⟨6275,2664,5699,47,879,3932168,87697012839323⟩,⟨6173,2655,5630,46,879,4044203,85315529029477⟩,⟨6183,2652,5659,46,834,4115779,86228883953505⟩],
    [⟨6317,2620,5691,47,923,3783736,84609664402656⟩,⟨6275,2664,5686,47,880,3882850,87214565929471⟩,⟨5817,2476,5281,43,834,3976400,65380311875412⟩,⟨6173,2655,5636,46,879,4067460,85548355672157⟩,⟨6183,2689,5659,46,891,4115779,88615877136303⟩],
    [⟨6218,2637,5616,47,981,3777544,82886123354059⟩,⟨6323,2655,5719,47,952,3873091,87885631943964⟩,⟨5817,2459,5278,43,835,3963960,64416969264000⟩,⟨6197,2655,5650,46,879,4052784,86090673748379⟩,⟨6183,2662,5659,46,891,4115779,86871723417794⟩],
    [⟨6274,2637,5659,47,1035,3783231,84471394617422⟩,⟨5922,2496,5359,44,921,3885730,68189003242809⟩,⟨5967,2538,5412,44,921,3965364,72205234550622⟩,⟨6201,2655,5651,46,935,4045170,86120921424622⟩,⟨6231,2671,5685,46,909,4090782,88468988867917⟩,⟨5901,2519,5380,43,837,4115779,70849127492278⟩],
    [⟨6323,2637,5696,47,1083,3785836,85850512417757⟩,⟨5944,2496,5376,44,973,3888551,68723487570283⟩,⟨5817,2484,5279,43,952,3968107,65726334334214⟩,⟨6269,2646,5702,46,980,4047518,87478302917714⟩,⟨6207,2653,5668,46,936,4093829,86643203279509⟩,⟨5754,2465,5248,42,861,4115779,64497028604026⟩],
    [⟨6274,2655,5691,47,1137,3904630,86787175352200⟩,⟨6249,2655,5672,46,1090,3988685,86897793982279⟩,⟨6225,2655,5676,46,1035,4073132,87059724116524⟩,⟨6207,2680,5677,46,992,4115779,88737654583348⟩],
    [⟨5817,2443,5267,43,1148,3918347,63218533770060⟩,⟨6249,2655,5676,46,1145,4004189,87042960577119⟩,⟨6273,2655,5706,46,1089,4051533,88208253673005⟩,⟨6206,2661,5670,46,1048,4104454,87223476522026⟩,⟨5776,2466,5264,42,964,4115779,65029891762017⟩],
    [⟨5879,2518,5360,44,1187,4018920,69356821295718⟩,⟨6183,2671,5647,46,1209,4081372,86944535110229⟩,⟨5902,2527,5381,43,1063,4115779,71302196100315⟩],
    [⟨5819,2474,5288,43,1230,3999281,65445641161041⟩,⟨6183,2671,5659,46,1329,4115779,87369813007847⟩],
    [⟨5019,2138,4543,37,1061,3922185,36010559135345⟩,⟨6230,2670,5694,46,1327,4115779,88682373612785⟩]]) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

end Pine71.Credits
end PartP16FenceRocky8

section PartP16FenceRocky9
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Contact.Spectrum Raw Tests
theorem snowy15at28 : Summit 28 15 210000000000000000 :=
  Summit.ridge (Biv.rocks (i:=3699920) (j:=4247919)
    (xs:=[]) (ys:=[⟨5916,2554,5421,43,4258526,74284366738050⟩,⟨5916,2554,5424,43,4274916,74385604522080⟩,⟨5939,2563,5447,43,4309059,75699113643529⟩,⟨5916,2554,5436,43,4332169,74791221483474⟩,⟨5939,2563,5461,43,4371833,76179743501263⟩,⟨5928,2559,5463,43,4415095,76007017060836⟩,⟨5919,2609,5464,43,4452364,79050732591580⟩,⟨5919,2609,5473,43,4494080,79371458668534⟩,⟨5841,2627,5440,43,4603095,79259444624596⟩,⟨5841,2627,5451,43,4649936,79655326632115⟩,⟨5795,2606,5407,42,4731717,77721238334467⟩,⟨5841,2627,5456,42,4799328,80791850732772⟩,⟨5841,2627,5473,42,4875940,81412216920267⟩,⟨5841,2627,5491,42,4955246,82071437708370⟩,⟨5617,2678,5316,41,5050776,79717845054506⟩,⟨5441,2719,5208,41,5148649,78069509089616⟩,⟨5441,2719,5231,41,5255747,78922138974370⟩,⟨5441,2719,5227,40,5388715,79871277140358⟩,⟨5441,2719,5257,40,5531982,81002544019781⟩,⟨5091,2799,5000,39,5692268,76802053784566⟩,⟨5091,2799,5004,38,5888616,78156399680667⟩,⟨4785,2870,4819,36,6477560,77130004563029⟩,⟨4513,2932,4656,33,7360108,77838893236366⟩,⟨4270,2988,4469,31,7667115,75779871165805⟩])
    (zs:=[
    [⟨5663,2376,5131,42,708,3919885,56714464309074⟩,⟨5972,2597,5466,45,834,4075502,76609173357378⟩,⟨5536,2405,5084,41,742,4221532,57358552738780⟩,⟨5835,2597,5387,44,861,4247919,74611531326908⟩],
    [⟨5663,2373,5131,42,716,3919885,56576871446299⟩,⟨5995,2588,5483,45,807,4075324,76699868457721⟩,⟨5536,2405,5084,41,741,4221532,57364047732564⟩,⟨5836,2597,5388,44,861,4247919,74654559623265⟩],
    [⟨5661,2376,5128,42,732,3913442,56634702616535⟩,⟨5972,2597,5463,45,834,4063615,76521608964212⟩,⟨5657,2465,5187,42,808,4176502,62607561594248⟩,⟨5901,2588,5436,44,807,4247919,75838732207736⟩],
    [⟨5661,2376,5128,42,732,3913442,56639356354175⟩,⟨5995,2588,5480,45,861,4063437,76590435049568⟩,⟨5536,2405,5074,41,766,4178043,57089993343182⟩,⟨5901,2588,5436,44,861,4247919,75824341660892⟩],
    [⟨5658,2376,5125,42,732,3910144,56561886583708⟩,⟨5656,2427,5158,42,749,4056533,59907449308539⟩,⟨5679,2465,5201,42,808,4166721,63044526462837⟩,⟨5901,2588,5436,44,861,4247919,75832492984517⟩],
    [⟨5620,2381,5101,42,832,3927811,56112974326324⟩,⟨5655,2427,5152,42,799,4034207,59727407914142⟩,⟨5635,2425,5161,42,808,4135339,59878559925609⟩,⟨5923,2588,5446,44,861,4235285,76193874436716⟩,⟨5926,2606,5455,44,861,4247919,77570441192275⟩],
    [⟨5621,2381,5100,42,833,3920419,56092508902682⟩,⟨5699,2419,5182,42,799,4023136,60212155555632⟩,⟨5657,2425,5174,42,784,4121313,60269860838386⟩,⟨5972,2579,5478,44,835,4217805,76802411324285⟩,⟨5926,2588,5455,44,861,4247919,76513841728111⟩],
    [⟨5619,2381,5099,42,833,3922466,56071533369385⟩,⟨5655,2427,5150,42,849,4025717,59669851272335⟩,⟨5655,2427,5173,42,824,4123360,60334758714735⟩,⟨5971,2578,5478,44,805,4220808,76759523156204⟩,⟨5926,2588,5455,44,861,4247919,76521969070187⟩],
    [⟨6057,2548,5491,45,948,3924963,74684133727190⟩,⟨6041,2579,5506,45,904,4031381,77003947247088⟩,⟨5635,2433,5156,42,850,4114113,60134879916661⟩,⟨5995,2579,5490,44,861,4197361,77232494214754⟩,⟨5949,2587,5472,44,861,4247919,77068318097029⟩],
    [⟨6080,2548,5505,45,1000,3912897,75154649314907⟩,⟨5578,2368,5067,41,871,4012237,55195378069952⟩,⟨5678,2425,5186,42,850,4106187,60623166956928⟩,⟨5995,2579,5490,44,904,4197361,77228635269989⟩,⟨5949,2587,5472,44,861,4247919,77076411010143⟩],
    [⟨6014,2565,5457,45,1053,3916511,74490773632887⟩,⟨5699,2427,5181,42,965,4018890,60562477093984⟩,⟨5578,2368,5087,41,871,4099215,55740401616512⟩,⟨6018,2579,5503,44,960,4180968,77679521108516⟩,⟨5995,2579,5506,44,904,4247919,77792208542530⟩],
    [⟨6085,2565,5511,45,1099,3921989,76340666063535⟩,⟨5555,2376,5053,41,1018,4025480,55160449496474⟩,⟨5577,2368,5088,41,920,4106787,55763260728216⟩,⟨5995,2587,5488,44,1012,4189256,77622463981805⟩,⟨5972,2588,5489,44,958,4247919,77726288598053⟩],
    [⟨5656,2433,5152,42,1208,4031061,59961222918774⟩,⟨5536,2381,5059,41,1023,4112809,55556093593045⟩,⟨5995,2588,5489,44,1120,4193308,77693471850564⟩,⟨5995,2588,5506,44,1066,4247919,78305456832976⟩],
    [⟨5515,2389,5052,41,1189,4150048,55693618309404⟩,⟨5972,2597,5484,44,1166,4242120,78046112549771⟩,⟨5657,2457,5183,41,1027,4247919,62815601648589⟩],
    [⟨5579,2389,5096,41,1188,4135133,56928835363862⟩,⟨5972,2597,5489,44,1292,4247919,78192022289760⟩],
    [⟨5578,2397,5094,41,1187,4129658,57265802105041⟩,⟨5972,2597,5489,44,1291,4247919,78213586229860⟩]]) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

end Pine71.Credits
end PartP16FenceRocky9
