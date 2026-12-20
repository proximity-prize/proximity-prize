import ProximityPrize.SubmissionLower.WiderDonorRegions

set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

namespace Koala7000.WiderDonor.RegionSums
open Finset P5_8_2
open scoped BigOperators
open qxVnKgd (T H twice_T H_even H_odd sum_poly_value sum_Icc_shift)
open P6_8_1 (inner four_H aoV band_value band_split kA delta prim quarter)

def II (x :ℤ) :ℤ := ∑ y∈Icc 1 x,low x x y
def lI (x :ℤ) :ℤ := ∑ y∈Icc (max 0 (2*x-2287)) (x-1),low x y y
def pG (x :ℤ) :ℤ :=
  ∑ y∈Icc (max 1 (x-1890)) (min (4575-2*x) ((4575-x)/2)),high x y 0 0
def one (x y :ℤ) :ℤ:=high x y (2*x+y-4575) 0
def uW (x :ℤ) :ℤ := ∑ y∈Icc (max (4576-2*x) (x-1890)) ((4575-x)/2),one x y
def y5 (x :ℤ) :ℤ := ∑ y∈Icc (4576-2*x) ((4575-x)/2),one x y
theorem low0 (x r :ℤ) (hx :0≤x) (hr :max 0 (x-1143)=r) :
    24*II x=delta (2*(x+1)*(x+2)-4*r^2) (-2) (-1) (-1) 1 (x+1) := by
  unfold II
  apply inner _ _ _ _ _ (by omega)
  intro y hy
  have hy :=mem_Icc.mp hy
  unfold low aoV
  rw [hr]
  linear_combination 2*twice_T (by omega :0≤x+1) - four_H (by omega :0≤y)
theorem cYR (x r l:ℤ) (hx :0≤x∧x≤2286)
    (hr :max 0 (x-1143)=r) (hl:max 0 (2*x-2287)=l) :
    24*lI x=delta (4-4*r^2) 4 1 (-1) l x := by
  unfold lI
  rw [hl]
  have h₀:0≤l:= by omega
  have h₁:l≤x-1+1 := by omega
  have h:=inner (fun y=>low x y y) (4-4*r^2) 4 1 (-1) h₁ ?_
  · rw [sub_add_cancel] at h
    exact h
  · intro y hy
    have hy :=mem_Icc.mp hy
    unfold low aoV
    rw [hr]
    linear_combination 2*twice_T (by omega :0≤y+1) - four_H (by omega :0≤y)
theorem high3 (x l u:ℤ) (hx :1≤x∧x≤2155)
    (hl:max 1 (x-1890)=l) (hu:min (4575-2*x) ((4575-x)/2)=u) :
    24*pG x=delta (5239520-x*(x+2)-x%2) (-2) (-1) (-1) l (u+1) := by
  unfold pG
  rw [hl,hu]
  have h₀:1≤l:= by omega
  apply inner _ _ _ _ _ (by omega)
  intro y hy
  have hy :=mem_Icc.mp hy
  unfold high aoV
  dsimp
  simp only [sub_zero]
  linear_combination -four_H (by omega :0≤x) - four_H (by omega :0≤y)
def oneA (x :ℤ) :ℤ :=
  let n:=5719-2*x
  let v :=9150-3*x
  let w:=4575-2*x
  4*n*(n+1)-v*(v+2)-w*(w+2)-x%2-1
def oneB (x :ℤ) :ℤ:=4*(9150-3*x)-8*(5719-2*x)
private theorem high_one (x l:ℤ) (hx :1526≤x∧x≤2287)
    (hl:4576-2*x≤l) (hu:l≤(4575-x)/2+1) :
    24*(∑ y∈Icc l ((4575-x)/2),one x y) =
      delta (oneA x) (oneB x) 0 0 l ((4575-x)/2+1) := by
  apply inner _ _ _ _ _ hu
  intro y hy
  have hy :=mem_Icc.mp hy
  have hp:x-2*(2*x+y-4575)-0=9150-3*x-2*y := by ring
  have ho:y-(2*x+y-4575)-0=4575-2*x := by ring
  unfold one high oneA oneB aoV
  dsimp
  rw [hp,ho]
  have h:=four_H (by omega :0≤9150-3*x-2*y)
  have h' := four_H (by omega :0≤4575-2*x)
  rw [show (9150-3*x-2*y)%2=x%2 by omega] at h
  rw [show (4575-2*x)%2=1 by omega] at h'
  linear_combination -h-h'
theorem high4 (x l:ℤ) (hx :1526≤x∧x≤2287)
    (hl:max (4576-2*x) (x-1890)=l) :
    24*uW x=delta (oneA x) (oneB x) 0 0 l ((4575-x)/2+1) := by
  unfold uW
  rw [hl]
  exact high_one x l hx (by omega) (by omega)
theorem high5 (x :ℤ) (hx :1526≤x∧x≤2287) :
    24*y5 x=delta (oneA x) (oneB x) 0 0 (4576-2*x) ((4575-x)/2+1) :=
  high_one x _ hx (by omega) (by omega)
theorem half0 (a i:ℤ) : (a+4*i)/2=a/2+2*i:= by omega
theorem half1 (a i:ℤ) : (a+4*i+1)/2=(a+1)/2+2*i:= by omega
theorem half2 (a i:ℤ) : (2*(a+4*i)-2287)/2=a+4*i-1144:= by omega
theorem half4 (a i:ℤ) : (a+4*i-1890)/2=(a-1890)/2+2*i:= by omega
theorem half5 (a i:ℤ) : (4575-2*(a+4*i)+1)/2=2288-(a+4*i) := by omega
theorem half6 (a i:ℤ) : (4575-(a+4*i))/2=(4575-a)/2-2*i:= by omega
theorem parity4 (a i:ℤ) : (a+4*i)%2=a%2 := by omega
private theorem half_neg2 (a i:ℤ) : (a-2*i+1)/2=(a+1)/2-i:= by omega
local notation "part!" a "," b "," c "," d "," v=>quarter _ _ a b c d v (by decide)
private theorem b0:kA II 0 1144 = 178664930444 := by
  have h (x :ℤ) (hx :0≤x∧x≤1143) :=low0 x 0 hx.1 (by omega)
  refine band_value _ _ _
    ((part! 0,56,432,640,44432255725) ?_)
    ((part! 48,392,912,640,44587967567) ?_)
    ((part! 216,968,1392,640,44744088389) ?_)
    ((part! 552,1784,1872,640,44900618763) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half1,Int.reduceAdd,Int.reduceSub,Int.reduceDiv]
    ring

private theorem b1 :kA II 1144 1143 = 1675857934036 := by
  have h (x :ℤ) (hx :1144≤x∧x≤2286) :=low0 x (x-1143) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 15007264272,157075736,109488,(-896),418948846173) ?_)
    ((part! 15046540032,157130312,108816,(-896),419292362203) ?_)
    ((part! 15085829400,157184552,108144,(-896),419635469825) ?_)
    ((part! 15125132280,157238456,107472,(-896),417981255835) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half1,Int.reduceAdd,Int.reduceSub,Int.reduceDiv]
    ring

private theorem b2 :kA lI 0 1144 = 35807943886 := by
  have h (x :ℤ) (hx :0≤x∧x≤1143) :=cYR x 0 0 (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0,40,144,128,8905116935) ?_)
    ((part! 24,136,240,128,8936308381) ?_)
    ((part! 72,280,336,128,8967581623) ?_)
    ((part! 168,472,432,128,8998936947) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half0,Int.reduceAdd,Int.reduceSub,Int.reduceDiv]
    ring

private theorem b3:kA lI 1144 1143 = 107173972334 := by
  have h (x :ℤ) (hx :1144≤x∧x≤2286) :=cYR x (x-1143) (2*x-2287) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 3006150576,31272440,(-329136),640,26840362549) ?_)
    ((part! 3013948128,31107992,(-328656),640,26809170817) ?_)
    ((part! 3021704592,30943784,(-328176),640,26777897003) ?_)
    ((part! 3029420040,30779816,(-327696),640,26746541965) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half0,half2,Int.reduceAdd,Int.reduceDiv]
    ring

private theorem b4 :kA pG 1 1525 = 2381497989090 := by
  have h (x :ℤ) (hx :1≤x∧x≤1525) :=high3 x 1 ((4575-x)/2) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 47925834552,(-246964),(-274284),208,596446349396) ?_)
    ((part! 47925752256,(-411460),(-274068),208,595300809904) ?_)
    ((part! 47925642528,(-521092),(-273972),208,595041842172) ?_)
    ((part! 47925478032,(-685372),(-273756),208,594708987618) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half6,half_neg2,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b5:kA pG 1526 366 = 199034744443 := by
  have h (x :ℤ) (hx :1526≤x∧x≤1891) :=high3 x 1 (4575-2*x) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 19485226968,(-139647040),(-145248),1792,50099598660) ?_)
    ((part! 19450297032,(-139719280),(-143904),1792,49967400088) ?_)
    ((part! 19415367360,(-139790944),(-142560),1792,49549292520) ?_)
    ((part! 19380401640,(-139861840),(-141216),1792,49418453175) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half5,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b6:kA pG 1892 264 = 30312460310 := by
  have h (x :ℤ) (hx :1892≤x∧x≤2155) :=high3 x (x-1890) (4575-2*x) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 6854314920,(-160872936),710448,2304,7685717105) ?_)
    ((part! 6814136400,(-160517208),712176,2304,7613763245) ?_)
    ((part! 6774056352,(-160160760),713904,2304,7542144533) ?_)
    ((part! 6734056128,(-159803304),715632,2304,7470835427) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half4,half5,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b7:kA uW 1526 630 = 37607150910 := by
  have h (x :ℤ) (hx :1526≤x∧x≤2155) :=high4 x (4576-2*x) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 3493008,20976288,109248,(-1152),9407452720) ?_)
    ((part! 10478952,21012408,108432,(-1152),9427831323) ?_)
    ((part! 14008320,21084672,107520,(-1152),9375738560) ?_)
    ((part! 21012120,21119976,106704,(-1152),9396128307) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b8:kA uW 2156 132 = 3570433713 := by
  have h (x :ℤ) (hx :2156≤x∧x≤2287) :=high4 x (x-1890) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 1510248960,(-67326528),729408,(-2304),916329920) ?_)
    ((part! 1493508312,(-66965352),727728,(-2304),900456601) ?_)
    ((part! 1476767760,(-66598848),725952,(-2304),884654870) ?_)
    ((part! 1460207280,(-66239352),724272,(-2304),868992322) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b9:kA y5 1526 762 = 42300205595 := by
  have h (x :ℤ) (hx :1526≤x∧x≤2287) :=high5 x hx
  refine band_value _ _ _
    ((part! 3493008,20976288,109248,(-1152),10572874142) ?_)
    ((part! 10478952,21012408,108432,(-1152),10577428728) ?_)
    ((part! 14008320,21084672,107520,(-1152),10572583440) ?_)
    ((part! 21012120,21119976,106704,(-1152),10577319285) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

theorem total1 : (1854522864480 : ℤ) ≤ ∑ x ∈ region 0, score 0 x := by
  change (1854522864480:ℤ) ≤ ∑ x∈(Icc (0:ℤ) 2286).sigma (fun q=>Icc 1 q),score 0 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (0:ℤ) 2286,II x
  rw [sum_Icc_shift]
  change _≤kA II 0 (1144+1143)
  rw [band_split II 0 1144 1143,show (0 + ↑(1144:ℕ) :ℤ)=1144 by decide,b0,b1] <;> decide
theorem total2 : (142981916220 : ℤ) ≤ ∑ x ∈ region 1, score 1 x := by
  change (142981916220:ℤ) ≤ ∑ x∈(Icc (0:ℤ) 2286).sigma (fun q=>Icc (max 0 (2*q-2287)) (q-1)),score 1 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (0:ℤ) 2286,lI x
  rw [sum_Icc_shift]
  change _≤kA lI 0 (1144+1143)
  rw [band_split lI 0 1144 1143,show (0 + ↑(1144:ℕ) :ℤ)=1144 by decide,b2,b3] <;> decide
theorem total3 : (2610845193843 : ℤ) ≤ ∑ x ∈ region 3, score 3 x := by
  change (2610845193843:ℤ) ≤ ∑ x∈(Icc (1:ℤ) 2155).sigma (fun p=>Icc (max 1 (p-1890)) (min (4575-2*p) ((4575-p)/2))),score 3 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1:ℤ) 2155,pG x
  rw [sum_Icc_shift]
  change _≤kA pG 1 (1525+(366+264))
  rw [band_split pG 1 1525 (366+264),show (1 + ↑(1525:ℕ) :ℤ)=1526 by decide,
    band_split pG 1526 366 264,show (1526 + ↑(366:ℕ) :ℤ)=1892 by decide,b4,b5,b6] <;> decide
theorem total4 : (41177584623 : ℤ) ≤ ∑ x ∈ region 4, score 4 x := by
  change (41177584623:ℤ) ≤ ∑ x∈(Icc (1526:ℤ) 2287).sigma (fun p=>Icc (max (4576-2*p) (p-1890)) ((4575-p)/2)),score 4 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1526:ℤ) 2287,uW x
  rw [sum_Icc_shift]
  change _≤kA uW 1526 (630+132)
  rw [band_split uW 1526 630 132,show (1526 + ↑(630:ℕ) :ℤ)=2156 by decide,b7,b8] <;> decide
theorem total5 : (42300205595 : ℤ) ≤ ∑ x ∈ region 5, score 5 x := by
  change (42300205595 :ℤ) ≤ ∑ x∈(Icc (1526:ℤ) 2287).sigma (fun p=>Icc (4576-2*p) ((4575-p)/2)),score 5 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1526:ℤ) 2287,y5 x
  rw [sum_Icc_shift]
  change _≤kA y5 1526 762
  rw [b9]

theorem total_left: (∑ x∈region 2,score 2 x)=4125183470980 := by
 change (∑ x∈(Icc (1:ℤ) 2287).sigma (fun o=>Icc (o-2923) 0),
   (1309880-H x.1))= _
 rw [sum_sigma]
 simp only [sum_const,nsmul_eq_mul]
 have hh (o:ℤ) (ho:o∈Icc (1:ℤ) 2287) : (#(Icc (o-2923) 0) :ℤ)=2924-o:= by
   have :=(mem_Icc.mp ho).2
   rw [Int.card_Icc_of_le _ _ (by omega)]
   omega
 rw [sum_congr rfl (fun o ho=> by rw [hh o ho]),sum_Icc_shift]
 let f (i:ℕ) :ℤ:=(2924-(1+(i:ℤ)))*(1309880-H (1+(i:ℤ)))
 change (∑ i∈range (2*1143+1),f i)= _
 rw [sum_range_succ,qxVnKgd.sum_pairs]
 have hp:=sum_poly_value (fun i=>f (2*i)+f (2*i+1)) 7656239833 (-5254126) (-5835) 4
   4125182742252 1143 ?_ (by decide)
 · rw [hp]
   have ht:f (2*1143)=728728:= by decide
   rw [ht]
   decide
 · intro i hi
   simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
   rw [show (1+2*(i:ℤ))=2*(i:ℤ)+1 by ring,H_odd (by omega),
     show (1+(2*(i:ℤ)+1))=2*((i:ℤ)+1) by ring,H_even (by omega)]
   unfold poly
   ring
theorem total_both: (∑ x∈region 6,score 6 x)=5277110350 := by
 change (∑ x∈(Icc (3051:ℤ) 3431).sigma (fun s=>Icc (4576-s) (2*s-4576)),
  (3431-x.1)*(3432-x.1))= _
 rw [sum_sigma]
 simp only [sum_const,nsmul_eq_mul]
 have hh (s :ℤ) (hs :s∈Icc (3051:ℤ) 3431) : (#(Icc (4576-s) (2*s-4576)) :ℤ)=3*s-9151:= by
  have :=(mem_Icc.mp hs).1
  rw [Int.card_Icc_of_le _ _ (by omega)]
  omega
 rw [sum_congr rfl (fun s hs=> by rw [hh s hs]),sum_Icc_shift]
 apply sum_poly_value _ 289560 432818 (-2281) 3 _ 381 _ (by decide)
 intro i _
 unfold poly
 ring

theorem kernel_floor_sum :
    8822288346091 ≤ ∑ q∈range 7101, ∑ u∈range (7497-q), kernelFloor q u (pick q u) := by
  have h := region_le
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  change (∑ x∈region 0,score 0 x)+((∑ x∈region 1,score 1 x) +
   ((∑ x∈region 2,score 2 x)+((∑ x∈region 3,score 3 x) +
     ((∑ x∈region 4,score 4 x)+((∑ x∈region 5,score 5 x) + ∑ x∈region 6,score 6 x)))))≤_ at h
  rw [total_left,total_both] at h
  have h0 := total1
  have h1 := total2
  have h3 := total3
  have h4 := total4
  have h5 := total5
  exact Int.ofNat_le.mp (show (8822288346091 : ℤ) ≤ _ by omega)

end Koala7000.WiderDonor.RegionSums
