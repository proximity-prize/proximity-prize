import ProximityPrize.SubmissionLower.Packed7045Independent_a585319a11cf37b7_0Bundle000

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
def lI (x :ℤ) :ℤ := ∑ y∈Icc (max 0 (2*x-2291)) (x-1),low x y y
def pG (x :ℤ) :ℤ :=
  ∑ y∈Icc (max 1 (x-1880)) (min (4583-2*x) ((4583-x)/2)),high x y 0 0
def one (x y :ℤ) :ℤ:=high x y (2*x+y-4583) 0
def uW (x :ℤ) :ℤ := ∑ y∈Icc (max (4584-2*x) (x-1880)) ((4583-x)/2),one x y
def y5 (x :ℤ) :ℤ := ∑ y∈Icc (4584-2*x) ((4583-x)/2),one x y
theorem low0 (x r :ℤ) (hx :0≤x) (hr :max 0 (x-1145)=r) :
    24*II x=delta (2*(x+1)*(x+2)-4*r^2) (-2) (-1) (-1) 1 (x+1) := by
  unfold II
  apply inner _ _ _ _ _ (by omega)
  intro y hy
  have hy :=mem_Icc.mp hy
  unfold low aoV
  rw [hr]
  linear_combination 2*twice_T (by omega :0≤x+1) - four_H (by omega :0≤y)
theorem cYR (x r l:ℤ) (hx :0≤x∧x≤2290)
    (hr :max 0 (x-1145)=r) (hl:max 0 (2*x-2291)=l) :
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
theorem high3 (x l u:ℤ) (hx :1≤x∧x≤2154)
    (hl:max 1 (x-1880)=l) (hu:min (4583-2*x) ((4583-x)/2)=u) :
    24*pG x=delta (5257848-x*(x+2)-x%2) (-2) (-1) (-1) l (u+1) := by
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
  let n:=5729-2*x
  let v :=9166-3*x
  let w:=4583-2*x
  4*n*(n+1)-v*(v+2)-w*(w+2)-x%2-1
def oneB (x :ℤ) :ℤ:=4*(9166-3*x)-8*(5729-2*x)
private theorem high_one (x l:ℤ) (hx :1528≤x∧x≤2291)
    (hl:4584-2*x≤l) (hu:l≤(4583-x)/2+1) :
    24*(∑ y∈Icc l ((4583-x)/2),one x y) =
      delta (oneA x) (oneB x) 0 0 l ((4583-x)/2+1) := by
  apply inner _ _ _ _ _ hu
  intro y hy
  have hy :=mem_Icc.mp hy
  have hp:x-2*(2*x+y-4583)-0=9166-3*x-2*y := by ring
  have ho:y-(2*x+y-4583)-0=4583-2*x := by ring
  unfold one high oneA oneB aoV
  dsimp
  rw [hp,ho]
  have h:=four_H (by omega :0≤9166-3*x-2*y)
  have h' := four_H (by omega :0≤4583-2*x)
  rw [show (9166-3*x-2*y)%2=x%2 by omega] at h
  rw [show (4583-2*x)%2=1 by omega] at h'
  linear_combination -h-h'
theorem high4 (x l:ℤ) (hx :1528≤x∧x≤2291)
    (hl:max (4584-2*x) (x-1880)=l) :
    24*uW x=delta (oneA x) (oneB x) 0 0 l ((4583-x)/2+1) := by
  unfold uW
  rw [hl]
  exact high_one x l hx (by omega) (by omega)
theorem high5 (x :ℤ) (hx :1528≤x∧x≤2291) :
    24*y5 x=delta (oneA x) (oneB x) 0 0 (4584-2*x) ((4583-x)/2+1) :=
  high_one x _ hx (by omega) (by omega)
theorem half0 (a i:ℤ) : (a+4*i)/2=a/2+2*i:= by omega
theorem half1 (a i:ℤ) : (a+4*i+1)/2=(a+1)/2+2*i:= by omega
theorem half2 (a i:ℤ) : (2*(a+4*i)-2291)/2=a+4*i-1146:= by omega
theorem half4 (a i:ℤ) : (a+4*i-1880)/2=(a-1880)/2+2*i:= by omega
theorem half5 (a i:ℤ) : (4583-2*(a+4*i)+1)/2=2292-(a+4*i) := by omega
theorem half6 (a i:ℤ) : (4583-(a+4*i))/2=(4583-a)/2-2*i:= by omega
theorem parity4 (a i:ℤ) : (a+4*i)%2=a%2 := by omega
private theorem half_neg2 (a i:ℤ) : (a-2*i+1)/2=(a+1)/2-i:= by omega
local notation "part!" a "," b "," c "," d "," v=>quarter _ _ a b c d v (by decide)
private theorem b0:kA II 0 1146 = 179917178014 := by
  have h (x :ℤ) (hx :0≤x∧x≤1145) :=low0 x 0 hx.1 (by omega)
  refine band_value _ _ _
    ((part! 0,56,432,640,45057559547) ?_)
    ((part! 48,392,912,640,45214911315) ?_)
    ((part! 216,968,1392,640,44744088389) ?_)
    ((part! 552,1784,1872,640,44900618763) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half1,Int.reduceAdd,Int.reduceSub,Int.reduceDiv]
    ring

private theorem b1 :kA II 1146 1145 = 1687610185411 := by
  have h (x :ℤ) (hx :1146≤x∧x≤2290) :=low0 x (x-1145) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 15086049432,157625384,109680,(-896),422890529068) ?_)
    ((part! 15125462616,157680056,109008,(-896),421228446639) ?_)
    ((part! 15164889432,157734392,108336,(-896),421573355203) ?_)
    ((part! 15204329784,157788392,107664,(-896),421917854501) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half1,Int.reduceAdd,Int.reduceSub,Int.reduceDiv]
    ring

private theorem b2 :kA lI 0 1146 = 36058787051 := by
  have h (x :ℤ) (hx :0≤x∧x≤1145) :=cYR x 0 0 (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0,40,144,128,9030374353) ?_)
    ((part! 24,136,240,128,9061894128) ?_)
    ((part! 72,280,336,128,8967581623) ?_)
    ((part! 168,472,432,128,8998936947) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half0,Int.reduceAdd,Int.reduceSub,Int.reduceDiv]
    ring

private theorem b3:kA lI 1146 1145 = 107925189659 := by
  have h (x :ℤ) (hx :1146≤x∧x≤2290) :=cYR x (x-1145) (2*x-2291) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 3021924072,31382120,(-329712),640,27028412698) ?_)
    ((part! 3029749008,31217384,(-329232),640,26997057087) ?_)
    ((part! 3037532784,31052888,(-328752),640,26965619681) ?_)
    ((part! 3045275472,30888632,(-328272),640,26934100193) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,half0,half2,Int.reduceAdd,Int.reduceDiv]
    ring

private theorem b4 :kA pG 1 1527 = 2397652218989 := by
  have h (x :ℤ) (hx :1≤x∧x≤1527) :=high3 x 1 ((4583-x)/2) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 48177606240,(-247396),(-274764),208,600082243732) ?_)
    ((part! 48177523800,(-412180),(-274548),208,599747858695) ?_)
    ((part! 48177413880,(-522004),(-274452),208,599487141403) ?_)
    ((part! 48177249096,(-686572),(-274236),208,598334975159) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half6,half_neg2,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b5:kA pG 1528 354 = 197028356471 := by
  have h (x :ℤ) (hx :1528≤x∧x≤1881) :=high3 x 1 (4583-2*x) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 19611012096,(-140087008),(-146400),1792,49602288832) ?_)
    ((part! 19575972072,(-140159824),(-145056),1792,49473406063) ?_)
    ((part! 19540932216,(-140232064),(-143712),1792,49040084456) ?_)
    ((part! 19505856120,(-140303536),(-142368),1792,48912577120) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half5,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b6:kA pG 1882 273 = 33457070886 := by
  have h (x :ℤ) (hx :1882≤x∧x≤2154) :=high3 x (x-1880) (4583-2*x) (by omega) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 7298529744,(-164894952),691248,2304,8478821660) ?_)
    ((part! 7257344352,(-164548824),692976,2304,8402094790) ?_)
    ((part! 7216255368,(-164201976),694704,2304,8325978378) ?_)
    ((part! 7175243472,(-163854120),696432,2304,8250176058) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,parity4,half4,half5,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b7:kA uW 1528 627 = 37563625479 := by
  have h (x :ℤ) (hx :1528≤x∧x≤2154) :=high4 x (4584-2*x) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 0,21013056,110016,(-1152),9380436000) ?_)
    ((part! 7004328,21049512,109200,(-1152),9401417009) ?_)
    ((part! 10533888,21122208,108288,(-1152),9413048040) ?_)
    ((part! 17556240,21157848,107472,(-1152),9368724430) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b8:kA uW 2155 137 = 3793560108 := by
  have h (x :ℤ) (hx :2155≤x∧x≤2291) :=high4 x (x-1880) (by omega) (by omega)
  refine band_value _ _ _
    ((part! 1556944560,(-67759224),730032,(-2304),972963985) ?_)
    ((part! 1540000896,(-67391424),728256,(-2304),956360160) ?_)
    ((part! 1523247168,(-67030920),726576,(-2304),940175463) ?_)
    ((part! 1506486960,(-66664896),724800,(-2304),924060500) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

private theorem b9:kA y5 1528 764 = 42596772059 := by
  have h (x :ℤ) (hx :1528≤x∧x≤2291) :=high5 x hx
  refine band_value _ _ _
    ((part! 0,21013056,110016,(-1152),10646615040) ?_)
    ((part! 7004328,21049512,109200,(-1152),10651569962) ?_)
    ((part! 10533888,21122208,108288,(-1152),10647052812) ?_)
    ((part! 17556240,21157848,107472,(-1152),10651534245) ?_)
    (by decide)
  all_goals
    intro i hi
    have hi:=mem_range.mp hi
    rw [h] <;> try omega
    simp only [delta,prim,poly,oneA,oneB,parity4,half6,zero_mul,add_zero,Int.reduceAdd,Int.reduceSub,Int.reduceDiv,Int.reduceMod]
    ring

theorem total1 : (1867527363425 : ℤ) ≤ ∑ x ∈ region 0, score 0 x := by
  change (1867527363425:ℤ) ≤ ∑ x∈(Icc (0:ℤ) 2290).sigma (fun q=>Icc 1 q),score 0 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (0:ℤ) 2290,II x
  rw [sum_Icc_shift]
  change _≤kA II 0 (1146+1145)
  rw [band_split II 0 1146 1145,show (0 + ↑(1146:ℕ) :ℤ)=1146 by decide,b0,b1] <;> decide
theorem total2 : (143983976710 : ℤ) ≤ ∑ x ∈ region 1, score 1 x := by
  change (143983976710:ℤ) ≤ ∑ x∈(Icc (0:ℤ) 2290).sigma (fun q=>Icc (max 0 (2*q-2291)) (q-1)),score 1 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (0:ℤ) 2290,lI x
  rw [sum_Icc_shift]
  change _≤kA lI 0 (1146+1145)
  rw [band_split lI 0 1146 1145,show (0 + ↑(1146:ℕ) :ℤ)=1146 by decide,b2,b3] <;> decide
theorem total3 : (2628137646346 : ℤ) ≤ ∑ x ∈ region 3, score 3 x := by
  change (2628137646346:ℤ) ≤ ∑ x∈(Icc (1:ℤ) 2154).sigma (fun p=>Icc (max 1 (p-1880)) (min (4583-2*p) ((4583-p)/2))),score 3 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1:ℤ) 2154,pG x
  rw [sum_Icc_shift]
  change _≤kA pG 1 (1527+(354+273))
  rw [band_split pG 1 1527 (354+273),show (1 + ↑(1527:ℕ) :ℤ)=1528 by decide,
    band_split pG 1528 354 273,show (1528 + ↑(354:ℕ) :ℤ)=1882 by decide,b4,b5,b6] <;> decide
theorem total4 : (41357185587 : ℤ) ≤ ∑ x ∈ region 4, score 4 x := by
  change (41357185587:ℤ) ≤ ∑ x∈(Icc (1528:ℤ) 2291).sigma (fun p=>Icc (max (4584-2*p) (p-1880)) ((4583-p)/2)),score 4 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1528:ℤ) 2291,uW x
  rw [sum_Icc_shift]
  change _≤kA uW 1528 (627+137)
  rw [band_split uW 1528 627 137,show (1528 + ↑(627:ℕ) :ℤ)=2155 by decide,b7,b8] <;> decide
theorem total5 : (42596772059 : ℤ) ≤ ∑ x ∈ region 5, score 5 x := by
  change (42596772059 :ℤ) ≤ ∑ x∈(Icc (1528:ℤ) 2291).sigma (fun p=>Icc (4584-2*p) ((4583-p)/2)),score 5 x
  rw [sum_sigma]
  change _ ≤ ∑ x∈Icc (1528:ℤ) 2291,y5 x
  rw [sum_Icc_shift]
  change _≤kA y5 1528 764
  rw [b9]

theorem total_left: (∑ x∈region 2,score 2 x)=4135813816489 := by
 change (∑ x∈(Icc (1:ℤ) 2291).sigma (fun o=>Icc (o-2919) 0),
   (1314462-H x.1))= _
 rw [sum_sigma]
 simp only [sum_const,nsmul_eq_mul]
 have hh (o:ℤ) (ho:o∈Icc (1:ℤ) 2291) : (#(Icc (o-2919) 0) :ℤ)=2920-o:= by
   have :=(mem_Icc.mp ho).2
   rw [Int.card_Icc_of_le _ _ (by omega)]
   omega
 rw [sum_congr rfl (fun o ho=> by rw [hh o ho]),sum_Icc_shift]
 let f (i:ℕ) :ℤ:=(2920-(1+(i:ℤ)))*(1314462-H (1+(i:ℤ)))
 change (∑ i∈range (2*1145+1),f i)= _
 rw [sum_range_succ,qxVnKgd.sum_pairs]
 have hp:=sum_poly_value (fun i=>f (2*i)+f (2*i+1)) 7672505939 (-5272434) (-5827) 4
   4135813095655 1145 ?_ (by decide)
 · rw [hp]
   have ht:f (2*1145)=720834:= by decide
   rw [ht]
   decide
 · intro i hi
   simp only [f,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
   rw [show (1+2*(i:ℤ))=2*(i:ℤ)+1 by ring,H_odd (by omega),
     show (1+(2*(i:ℤ)+1))=2*((i:ℤ)+1) by ring,H_even (by omega)]
   unfold poly
   ring
theorem total_both: (∑ x∈region 6,score 6 x)=5314126532 := by
 change (∑ x∈(Icc (3056:ℤ) 3437).sigma (fun s=>Icc (4584-s) (2*s-4584)),
  (3437-x.1)*(3438-x.1))= _
 rw [sum_sigma]
 simp only [sum_const,nsmul_eq_mul]
 have hh (s :ℤ) (hs :s∈Icc (3056:ℤ) 3437) : (#(Icc (4584-s) (2*s-4584)) :ℤ)=3*s-9167:= by
  have :=(mem_Icc.mp hs).1
  rw [Int.card_Icc_of_le _ _ (by omega)]
  omega
 rw [sum_congr rfl (fun s hs=> by rw [hh s hs]),sum_Icc_shift]
 apply sum_poly_value _ 145542 435863 (-2288) 3 _ 382 _ (by decide)
 intro i _
 unfold poly
 ring

theorem kernel_floor_sum :
    8864730887148 ≤ ∑ q∈range 7091, ∑ u∈range (7501-q), kernelFloor q u (pick q u) := by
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
  exact Int.ofNat_le.mp (show (8864730887148 : ℤ) ≤ _ by omega)

end Koala7000.WiderDonor.RegionSums
