-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart215
set_option linter.all false

set_option Elab.async false

noncomputable section
namespace mHU
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxHeartbeats 180000
open mn6
set_option maxHeartbeats 1600000
theorem mIf(a b:ℕ):Nat.div a b=a/b:=rfl
def mn(x y:ℕ):ℕ:=cond (Nat.ble x y) x y
def mx(x y:ℕ):ℕ:=cond (Nat.ble x y) y x
theorem mIa(x y:ℕ):mn x y=min x y:=by
 unfold mn
 by_cases h:x≤y
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble x y=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,Nat.min_def,h]
theorem mIe(x y:ℕ):mx x y=max x y:=by
 unfold mx
 by_cases h:x≤y
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble x y=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,Nat.max_def,h]
theorem mHV{α:Type}(a b:ℕ)(x y:α):cond (Nat.ble a b) x y=if a≤b then x else y:=by
 by_cases h:a≤b
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble a b=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,h]
theorem mHW{α:Type}(a b:ℕ)(x y:α):cond (Nat.blt a b) x y=if a<b then x else y:=by
 by_cases h:a<b
 · simp[Nat.blt_eq.mpr h,h]
 · have:Nat.blt a b=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h
   simp[this,h]
def psF(n a b:ℕ):ℕ:=
 Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 6 n) a) b) (Nat.mul (Nat.mul (Nat.mul 3 (Nat.add a b)) n) (Nat.sub n 1)))
  (Nat.mul (Nat.mul n (Nat.sub n 1)) (Nat.add (Nat.mul 2 (Nat.sub n 1)) 1))
theorem mIk(n a b:ℕ):psF n a b=mpF n a b:=by
 unfold psF mpF;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
def rcF(N a:ℕ):ℕ:=Nat.mul (Nat.mul 3 (Nat.sub N a)) (Nat.add (Nat.sub N a) 1)
theorem mIm(N a:ℕ):rcF N a=mpJ N a:=by
 unfold rcF mpJ;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
def rwF(N a:ℕ):ℕ:=psF (Nat.sub N a) a 1
theorem mIq(N a:ℕ):rwF N a=mpL N a:=by
 unfold rwF mpL;simp only[mIk,Nat.sub_eq]
def reF(N k a:ℕ):ℕ:=psF (Nat.sub N (mx (Nat.add k 1) a)) (Nat.sub (mx (Nat.add k 1) a) k)
 (Nat.sub (Nat.add (mx (Nat.add k 1) a) 1) a)
theorem mIo(N k a:ℕ):reF N k a=mpK N k a:=by
 unfold reF mpK;simp only[mIk,Nat.sub_eq,Nat.add_eq,mIe]
def mH7(J t:ℕ):ℕ:=Nat.sub J t
def mH5(B J t:ℕ):ℕ:=mn J (Nat.sub (Nat.sub (Nat.add B (Nat.mul 2 J)) 1) t)
def mHY(B J t:ℕ):ℕ:=Nat.sub (Nat.add B (Nat.mul 2 J)) t
def mIw(B J t:ℕ):ℕ:=Nat.sub (Nat.add (mH5 B J t) 1) (mH7 J t)
def mIi(B J t:ℕ):ℕ:=
 mn (mIw B J t) (Nat.div (Nat.add (Nat.sub (mHY B J t) (mH7 J t)) 1) 2)
theorem mH8(J t:ℕ):mH7 J t=low J t:=rfl
theorem mH6(B J t:ℕ):mH5 B J t=high B J t:=by
 unfold mH5 high;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,mIa]
theorem mHZ(B J t:ℕ):mHY B J t=edge B J t:=by
 unfold mHY edge;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
theorem mIx(B J t:ℕ):mIw B J t=width B J t:=by
 unfold mIw width;simp only[Nat.add_eq,Nat.sub_eq,mH6,mH8]
theorem mIj(B J t:ℕ):mIi B J t=bm1 B J t:=by
 unfold mIi bm1;simp only[Nat.add_eq,Nat.sub_eq,mIf,mIa,mIx,mHZ,mH8]
def pvF(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 Nat.sub (Nat.add (stat (mH7 J t)) (stat (Nat.add (mHY B J t) 1)))
  (Nat.add (stat (Nat.add (mH7 J t) (mIi B J t))) (stat (Nat.sub (Nat.add (mHY B J t) 1) (mIi B J t))))
theorem mIl(B J t:ℕ)(stat:ℕ→ℕ):pvF B J t stat=mpq B J t stat:=by
 unfold pvF mpq;simp only[Nat.add_eq,Nat.sub_eq,mH8,mHZ,mIj]
def cvF(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 Nat.sub (stat (mH7 J t)) (stat (Nat.add (mH7 J t) (mIw B J t)))
theorem mHX(B J t:ℕ)(stat:ℕ→ℕ):cvF B J t stat=moG B J t stat:=by
 unfold cvF moG;simp only[Nat.add_eq,Nat.sub_eq,mH8,mIx]
def tcF(omitted:ℕ)(fuel:ℕ):ℕ→ℕ→ℕ:=
 Nat.rec (motive:=fun _=>ℕ→ℕ→ℕ) (fun lo _=>lo)
  (fun _ ih lo hi=>
   cond (Nat.blt (Nat.add lo 1) hi)
    (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
     (ih (Nat.div (Nat.add lo hi) 2) hi) (ih lo (Nat.div (Nat.add lo hi) 2)))
    lo) fuel
theorem mIt(omitted n lo hi:ℕ):tcF omitted (n+1) lo hi =
  cond (Nat.blt (Nat.add lo 1) hi)
   (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
    (tcF omitted n (Nat.div (Nat.add lo hi) 2) hi) (tcF omitted n lo (Nat.div (Nat.add lo hi) 2)))
   lo:=rfl
theorem mIs(omitted fuel lo hi:ℕ):tcF omitted fuel lo hi=mqQ omitted fuel lo hi:=by
 induction fuel generalizing lo hi with
 | zero=>rfl
 | succ n ih=>
  rw[mIt]
  simp only[mqQ,mHV,mHW,Nat.add_eq,Nat.mul_eq,mIf]
  by_cases h:lo+1<hi
  · simp only[h,ite_true]
    by_cases h2:(lo+hi)/2*((lo+hi)/2+1)≤2*omitted
    · simp only[h2,ite_true];exact ih _ _
    · simp only[h2,ite_false];exact ih _ _
  · simp[h]
def mIu(B J t:ℕ):ℕ:=
 cond (Nat.ble (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) (Nat.mul (mIw B J t) (Nat.sub (Nat.add B 1) (mH5 B J t))))
  (Nat.sub B (Nat.div (Nat.sub (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) 1) (mIw B J t)))
  (mn B (Nat.add (mH7 J t)
   (tcF (Nat.sub (Nat.div (cvF B J t (rcF (Nat.add B 1))) 6) (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6)) 16 0
    (Nat.add (mIw B J t) 1))))
theorem mIn:rcF=mpJ:=funext fun N=>funext fun a=>mIm N a
theorem mIr:rwF=mpL:=funext fun N=>funext fun a=>mIq N a
theorem mIp(N k:ℕ):reF N k=mpK N k:=funext fun a=>mIo N k a
theorem mIv(B J t:ℕ):mIu B J t=threshold B J t:=by
 unfold mIu threshold
 simp only[mHV,Nat.add_eq,Nat.sub_eq,mIf,mIa,mIl,mHX,mIn,mIx,mH6,
  mH8,mIs,mpp,moG,Nat.mul_eq]
 rfl
def mIg(B J t:ℕ):ℕ:=
 Nat.div (Nat.sub (Nat.add (Nat.mul (pvF B J t (rcF (Nat.add B 1))) (mIu B J t))
   (cvF B J t (reF (Nat.add B 1) (mIu B J t))))
  (pvF B J t (rwF (Nat.add B 1)))) 6
theorem mIh(B J t:ℕ):mIg B J t=mpf B J t:=by
 unfold mIg mpf
 simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,mIf,mIv,mIl,mHX,mIn,mIr,mIp,
  mpp,mps,moQ]
def lp(f:ℕ→ℕ)(n:ℕ):ℕ:=Nat.rec (motive:=fun _=>ℕ) 0 (fun k acc=>Nat.add acc (f k)) n
theorem mH9(g:ℕ→ℕ)(f:ℕ→ℕ)(h:∀k,g k=f k)(n:ℕ):lp g n=fCI f n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  show Nat.add _ _=fCI f n+f n
  rw[←h n];exact congrArg (· + g n) ih
def mIb(B J:ℕ):ℕ:=lp (fun i=>mIg B J (Nat.add J i)) (Nat.add B J)
theorem mIc(B J:ℕ):mIb B J=mpc B J:=by
 unfold mIb mpc mox
 exact mH9 _ _ (fun i=>mIh B J (J+i)) _
theorem mId(B J total:ℕ)(h:Nat.beq (mIb B J) total=true):mpc B J=total:=by
 rw[←mIc];exact Nat.eq_of_beq_eq_true h
end mHU
end
