import ProximityPrize.SubmissionLower.LegacyPart215
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace MiscMom
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxHeartbeats 180000
open P1_7_1_3
set_option maxHeartbeats 1600000
theorem nat_div_eq(a b:ℕ):Nat.div a b=a/b:=rfl
def mn(x y:ℕ):ℕ:=cond (Nat.ble x y) x y
def mx(x y:ℕ):ℕ:=cond (Nat.ble x y) y x
theorem mn_eq(x y:ℕ):mn x y=min x y:=by
 unfold mn
 by_cases h:x≤y
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble x y=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,Nat.min_def,h]
theorem mx_eq(x y:ℕ):mx x y=max x y:=by
 unfold mx
 by_cases h:x≤y
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble x y=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,Nat.max_def,h]
theorem cond_ble{α:Type}(a b:ℕ)(x y:α):cond (Nat.ble a b) x y=if a≤b then x else y:=by
 by_cases h:a≤b
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble a b=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,h]
theorem cond_blt{α:Type}(a b:ℕ)(x y:α):cond (Nat.blt a b) x y=if a<b then x else y:=by
 by_cases h:a<b
 · simp[Nat.blt_eq.mpr h,h]
 · have:Nat.blt a b=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h
   simp[this,h]
def psF(n a b:ℕ):ℕ:=
 Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 6 n) a) b) (Nat.mul (Nat.mul (Nat.mul 3 (Nat.add a b)) n) (Nat.sub n 1)))
  (Nat.mul (Nat.mul n (Nat.sub n 1)) (Nat.add (Nat.mul 2 (Nat.sub n 1)) 1))
theorem psF_eq(n a b:ℕ):psF n a b=productSum6 n a b:=by
 unfold psF productSum6;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
def rcF(N a:ℕ):ℕ:=Nat.mul (Nat.mul 3 (Nat.sub N a)) (Nat.add (Nat.sub N a) 1)
theorem rcF_eq(N a:ℕ):rcF N a=rampCount6 N a:=by
 unfold rcF rampCount6;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
def rwF(N a:ℕ):ℕ:=psF (Nat.sub N a) a 1
theorem rwF_eq(N a:ℕ):rwF N a=rampWeight6 N a:=by
 unfold rwF rampWeight6;simp only[psF_eq,Nat.sub_eq]
def reF(N k a:ℕ):ℕ:=psF (Nat.sub N (mx (Nat.add k 1) a)) (Nat.sub (mx (Nat.add k 1) a) k)
 (Nat.sub (Nat.add (mx (Nat.add k 1) a) 1) a)
theorem reF_eq(N k a:ℕ):reF N k a=rampExcess6 N k a:=by
 unfold reF rampExcess6;simp only[psF_eq,Nat.sub_eq,Nat.add_eq,mx_eq]
def lowF(J t:ℕ):ℕ:=Nat.sub J t
def highF(B J t:ℕ):ℕ:=mn J (Nat.sub (Nat.sub (Nat.add B (Nat.mul 2 J)) 1) t)
def edgeF(B J t:ℕ):ℕ:=Nat.sub (Nat.add B (Nat.mul 2 J)) t
def widthF(B J t:ℕ):ℕ:=Nat.sub (Nat.add (highF B J t) 1) (lowF J t)
def peakF(B J t:ℕ):ℕ:=
 mn (widthF B J t) (Nat.div (Nat.add (Nat.sub (edgeF B J t) (lowF J t)) 1) 2)
theorem lowF_eq(J t:ℕ):lowF J t=low J t:=rfl
theorem highF_eq(B J t:ℕ):highF B J t=high B J t:=by
 unfold highF high;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,mn_eq]
theorem edgeF_eq(B J t:ℕ):edgeF B J t=edge B J t:=by
 unfold edgeF edge;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
theorem widthF_eq(B J t:ℕ):widthF B J t=width B J t:=by
 unfold widthF width;simp only[Nat.add_eq,Nat.sub_eq,highF_eq,lowF_eq]
theorem peakF_eq(B J t:ℕ):peakF B J t=peak B J t:=by
 unfold peakF peak;simp only[Nat.add_eq,Nat.sub_eq,nat_div_eq,mn_eq,widthF_eq,edgeF_eq,lowF_eq]
def pvF(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 Nat.sub (Nat.add (stat (lowF J t)) (stat (Nat.add (edgeF B J t) 1)))
  (Nat.add (stat (Nat.add (lowF J t) (peakF B J t))) (stat (Nat.sub (Nat.add (edgeF B J t) 1) (peakF B J t))))
theorem pvF_eq(B J t:ℕ)(stat:ℕ→ℕ):pvF B J t stat=pivotVolume6 B J t stat:=by
 unfold pvF pivotVolume6;simp only[Nat.add_eq,Nat.sub_eq,lowF_eq,edgeF_eq,peakF_eq]
def cvF(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 Nat.sub (stat (lowF J t)) (stat (Nat.add (lowF J t) (widthF B J t)))
theorem cvF_eq(B J t:ℕ)(stat:ℕ→ℕ):cvF B J t stat=columnVolume6 B J t stat:=by
 unfold cvF columnVolume6;simp only[Nat.add_eq,Nat.sub_eq,lowF_eq,widthF_eq]
def tcF(omitted:ℕ)(fuel:ℕ):ℕ→ℕ→ℕ:=
 Nat.rec (motive:=fun _=>ℕ→ℕ→ℕ) (fun lo _=>lo)
  (fun _ ih lo hi=>
   cond (Nat.blt (Nat.add lo 1) hi)
    (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
     (ih (Nat.div (Nat.add lo hi) 2) hi) (ih lo (Nat.div (Nat.add lo hi) 2)))
    lo) fuel
theorem tcF_succ(omitted n lo hi:ℕ):tcF omitted (n+1) lo hi =
  cond (Nat.blt (Nat.add lo 1) hi)
   (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
    (tcF omitted n (Nat.div (Nat.add lo hi) 2) hi) (tcF omitted n lo (Nat.div (Nat.add lo hi) 2)))
   lo:=rfl
theorem tcF_eq(omitted fuel lo hi:ℕ):tcF omitted fuel lo hi=triangularCut omitted fuel lo hi:=by
 induction fuel generalizing lo hi with
 | zero=>rfl
 | succ n ih=>
  rw[tcF_succ]
  simp only[triangularCut,cond_ble,cond_blt,Nat.add_eq,Nat.mul_eq,nat_div_eq]
  by_cases h:lo+1<hi
  · simp only[h,ite_true]
    by_cases h2:(lo+hi)/2*((lo+hi)/2+1)≤2*omitted
    · simp only[h2,ite_true];exact ih _ _
    · simp only[h2,ite_false];exact ih _ _
  · simp[h]
def thrF(B J t:ℕ):ℕ:=
 cond (Nat.ble (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) (Nat.mul (widthF B J t) (Nat.sub (Nat.add B 1) (highF B J t))))
  (Nat.sub B (Nat.div (Nat.sub (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) 1) (widthF B J t)))
  (mn B (Nat.add (lowF J t)
   (tcF (Nat.sub (Nat.div (cvF B J t (rcF (Nat.add B 1))) 6) (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6)) 16 0
    (Nat.add (widthF B J t) 1))))
theorem rcF_fun:rcF=rampCount6:=funext fun N=>funext fun a=>rcF_eq N a
theorem rwF_fun:rwF=rampWeight6:=funext fun N=>funext fun a=>rwF_eq N a
theorem reF_fun(N k:ℕ):reF N k=rampExcess6 N k:=funext fun a=>reF_eq N k a
theorem thrF_eq(B J t:ℕ):thrF B J t=threshold B J t:=by
 unfold thrF threshold
 simp only[cond_ble,Nat.add_eq,Nat.sub_eq,nat_div_eq,mn_eq,pvF_eq,cvF_eq,rcF_fun,widthF_eq,highF_eq,
  lowF_eq,tcF_eq,pivotRank6,columnVolume6,Nat.mul_eq]
 rfl
def offF(B J t:ℕ):ℕ:=
 Nat.div (Nat.sub (Nat.add (Nat.mul (pvF B J t (rcF (Nat.add B 1))) (thrF B J t))
   (cvF B J t (reF (Nat.add B 1) (thrF B J t))))
  (pvF B J t (rwF (Nat.add B 1)))) 6
theorem offF_eq(B J t:ℕ):offF B J t= offsetEstimate B J t:=by
 unfold offF offsetEstimate
 simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,nat_div_eq,thrF_eq,pvF_eq,cvF_eq,rcF_fun,rwF_fun,reF_fun,
  pivotRank6,pivotWeight6,excess6]
def lp(f:ℕ→ℕ)(n:ℕ):ℕ:=Nat.rec (motive:=fun _=>ℕ) 0 (fun k acc=>Nat.add acc (f k)) n
theorem lp_eq(g:ℕ→ℕ)(f:ℕ→ℕ)(h:∀k,g k=f k)(n:ℕ):lp g n=evaluate f n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  show Nat.add _ _=evaluate f n+f n
  rw[←h n];exact congrArg (· + g n) ih
def momF(B J:ℕ):ℕ:=lp (fun i=>offF B J (Nat.add J i)) (Nat.add B J)
theorem momF_eq(B J:ℕ):momF B J=momentEstimate B J:=by
 unfold momF momentEstimate blockEstimate
 exact lp_eq _ _ (fun i=>offF_eq B J (J+i)) _
theorem moment_of_fast(B J total:ℕ)(h:Nat.beq (momF B J) total=true):momentEstimate B J=total:=by
 rw[←momF_eq];exact Nat.eq_of_beq_eq_true h
end MiscMom
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
noncomputable section
namespace KShort
set_option Elab.async false
set_option linter.all false
set_option synthInstance.maxHeartbeats 180000
open P1_7_1_3 (blockEstimate block_append momentEstimate)
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
namespace Row0
def bank(w:ℕ):P1_7.Bank:=⟨⟨760,1062,219,w⟩,12802161377280,33819070329⟩
private theorem receipt:momentEstimate 1062 219=33819070329:=MiscMom.moment_of_fast 1062 219 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=760) (B:=1062) (J:=219) (N:=12802161377280) (M:=33819070329)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row0
namespace Row1
def bank(w:ℕ):P1_7.Bank:=⟨⟨871,1217,251,w⟩,19255759208448,58267679675⟩
private theorem receipt:momentEstimate 1217 251=58267679675:=MiscMom.moment_of_fast 1217 251 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=871) (B:=1217) (J:=251) (N:=19255759208448) (M:=58267679675)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row1
namespace Row3
def bank(w:ℕ):P1_7.Bank:=⟨⟨977,1365,282,w⟩,27193228132352,92265005105⟩
private theorem receipt:momentEstimate 1365 282=92265005105:=MiscMom.moment_of_fast 1365 282 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=977) (B:=1365) (J:=282) (N:=27193228132352) (M:=92265005105)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row3
namespace Row5
def bank(w:ℕ):P1_7.Bank:=⟨⟨1237,1728,357,w⟩,55129899794432,236653480134⟩
private theorem receipt:momentEstimate 1728 357=236653480134:=MiscMom.moment_of_fast 1728 357 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1237) (B:=1728) (J:=357) (N:=55129899794432) (M:=236653480134)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row5
namespace Row10
def bank(w:ℕ):P1_7.Bank:=⟨⟨2237,3127,645,w⟩,325236093878272,2528940567927⟩
private theorem receipt:momentEstimate 3127 645=2528940567927:=MiscMom.moment_of_fast 3127 645 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=2237) (B:=3127) (J:=645) (N:=325236093878272) (M:=2528940567927)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row10
namespace Row11
def bank(w:ℕ):P1_7.Bank:=⟨⟨3627,5068,1048,w⟩,1387348936359936,17465162298552⟩
private theorem receipt:momentEstimate 5068 1048=17465162298552:=MiscMom.moment_of_fast 5068 1048 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=3627) (B:=5068) (J:=1048) (N:=1387348936359936) (M:=17465162298552)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row11
namespace Row13
def bank(w:ℕ):P1_7.Bank:=⟨⟨4148,5796,1200,w⟩,2076785410310144,29899329427534⟩
private theorem receipt:momentEstimate 5796 1200=29899329427534:=MiscMom.moment_of_fast 5796 1200 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=4148) (B:=5796) (J:=1200) (N:=2076785410310144) (M:=29899329427534)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row13
namespace Row14
def bank(w:ℕ):P1_7.Bank:=⟨⟨4769,6663,1379,w⟩,3154517829877760,52193807912618⟩
private theorem receipt:momentEstimate 6663 1379=52193807912618:=MiscMom.moment_of_fast 6663 1379 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=4769) (B:=6663) (J:=1379) (N:=3154517829877760) (M:=52193807912618)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row14
namespace Row17
def bank(w:ℕ):P1_7.Bank:=⟨⟨452,630,132,w⟩,2732591153152,4263979417⟩
private theorem receipt:momentEstimate 630 132=4263979417:=MiscMom.moment_of_fast 630 132 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=452) (B:=630) (J:=132) (N:=2732591153152) (M:=4263979417)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row17
namespace Row18
def bank(w:ℕ):P1_7.Bank:=⟨⟨513,715,150,w⟩,3993643515904,7069825871⟩
private theorem receipt:momentEstimate 715 150=7069825871:=MiscMom.moment_of_fast 715 150 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=513) (B:=715) (J:=150) (N:=3993643515904) (M:=7069825871)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row18
namespace Row22
def bank(w:ℕ):P1_7.Bank:=⟨⟨590,822,175,w⟩,6134305914880,12472818008⟩
private theorem receipt:momentEstimate 822 175=12472818008:=MiscMom.moment_of_fast 822 175 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=590) (B:=822) (J:=175) (N:=6134305914880) (M:=12472818008)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row22
namespace Row23
def bank(w:ℕ):P1_7.Bank:=⟨⟨759,1057,224,w⟩,12986430259200,33902411752⟩
private theorem receipt:momentEstimate 1057 224=33902411752:=MiscMom.moment_of_fast 1057 224 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=759) (B:=1057) (J:=224) (N:=12986430259200) (M:=33902411752)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row23
namespace Row27
def bank(w:ℕ):P1_7.Bank:=⟨⟨1040,1449,307,w⟩,33357674577920,119448313737⟩
private theorem receipt:momentEstimate 1449 307=119448313737:=MiscMom.moment_of_fast 1449 307 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1040) (B:=1449) (J:=307) (N:=33357674577920) (M:=119448313737)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row27
namespace Row28
def bank(w:ℕ):P1_7.Bank:=⟨⟨1410,1965,415,w⟩,82842096762880,402352377812⟩
private theorem receipt:momentEstimate 1965 415=402352377812:=MiscMom.moment_of_fast 1965 415 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1410) (B:=1965) (J:=415) (N:=82842096762880) (M:=402352377812)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row28
namespace Row29
def bank(w:ℕ):P1_7.Bank:=⟨⟨1563,2179,456,w⟩,112047562424320,603796303809⟩
private theorem receipt:momentEstimate 2179 456=603796303809:=MiscMom.moment_of_fast 2179 456 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1563) (B:=2179) (J:=456) (N:=112047562424320) (M:=603796303809)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row29
namespace Row31
def bank(w:ℕ):P1_7.Bank:=⟨⟨3212,4477,943,w⟩,975550719983616,10792945467574⟩
private theorem receipt:momentEstimate 4477 943=10792945467574:=MiscMom.moment_of_fast 4477 943 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=3212) (B:=4477) (J:=943) (N:=975550719983616) (M:=10792945467574)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row31
namespace Row33
def bank(w:ℕ):P1_7.Bank:=⟨⟨2790,3888,821,w⟩,640622005059584,6152853221308⟩
private theorem receipt:momentEstimate 3888 821=6152853221308:=MiscMom.moment_of_fast 3888 821 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=2790) (B:=3888) (J:=821) (N:=640622005059584) (M:=6152853221308)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row33
end KShort
end
end
