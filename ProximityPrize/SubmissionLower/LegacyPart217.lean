-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart216
import ArkLib.Data.Finset.WeightedSimplex
import Mathlib.RingTheory.Nilpotent.Basic
import ArkLib.ToMathlib.MvPolynomial.SupportWeight
set_option linter.all false

set_option Elab.async false

noncomputable section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_R6966ProofHelperWindowPrefix
section Merged_R6966ProofHelperWindowPrefix
namespace lBH.mIB
open Finset
open a6C (Shape lGd)
open mHs (mHB)
set_option maxHeartbeats 1100000
private theorem mII(stop B J w:ℕ)(hw:0<w):
  (∑W∈range stop,(mHB B J w W).card) =
   ∑q∈range (B+1), ∑j∈range (min q J+1),(stop+j-w*q):=by
 let s:Shape:=⟨0,B,J,0⟩
 have point (t:ℕ×ℕ):
   (∑W∈range stop,if w*t.2+(w-1)*t.1≤W then 1 else 0) =
    stop+t.1-w*(t.1+t.2):=by
  have hj:t.1≤w*(t.1+t.2):=by
   have h:=Nat.mul_le_mul_right (t.1+t.2) (show 1≤w from hw)
   omega
  have eq:=mdp.aRo stop t.1 (w*(t.1+t.2)) 0 1 hj
  rw[Nat.sub_zero,Nat.one_mul] at eq
  rw[←eq]
  apply sum_congr rfl
  intro W hW
  simp only[Nat.add_zero,mem_range.mp hW,and_true]
  have rel:w*(t.1+t.2)=w*t.2+(w-1)*t.1+t.1:=by
   rw[Nat.mul_add]
   have exp:=congrArg (fun v=>v*t.1) (Nat.sub_add_cancel hw:w-1+1=w)
   rw[Nat.add_mul,Nat.one_mul] at exp
   omega
  simp only[rel,Nat.add_le_add_iff_right]
 calc
  _= ∑W∈range stop, ∑t∈lBG.positions (B+1) (J+1),
     if w*t.2+(w-1)*t.1≤W then 1 else 0:=by
   apply sum_congr rfl
   intro W _
   rw[mHB,card_filter]
  _= ∑t∈lBG.positions (B+1) (J+1),(stop+t.1-w*(t.1+t.2)):=by
   rw[sum_comm];exact sum_congr rfl (fun t _=>point t)
  _= ∑j∈range (J+1), ∑q∈Ico j (B+1),(stop+j-w*q):=by
   rw[lBG.positions,sum_filter,sum_product]
   apply sum_congr rfl
   intro j _
   rw[←sum_filter]
   have range_eq:(range (B+1)).filter (fun i=>j+i<B+1)=range (B+1-j):=by
    ext i;simp only[mem_filter,mem_range];omega
   rw[range_eq,sum_Ico_eq_sum_range]
  _=_:=mdp.miU s (fun q j=>stop+j-w*q)
private def mIS(stop n w:ℕ):ℕ:=
 let moment:=n*(n+1)*(n+2)
 (3*stop*(n+1)*(n+2)+moment-2*w*moment)/6
private def mIQ(stop n r J w:ℕ):ℕ:=
 let length:=r-n
 (length*(2*stop*(J+1)+J*(J+1))-w*(J+1)*(r+n+1)*length)/2
def volume(stop B J w:ℕ):ℕ:=
 if stop=0 then 0 else
  let last:=min B ((stop-1)/w)
  let n:=min last J
  let length:=min (last+1) J-(w*(last+1)-stop)
  mIS stop n w+mIQ stop n last J w +
   if last<B then length*(length+1)/2 else 0
private theorem mIN(stop q J w:ℕ)(akE:w*q≤ stop):
  2*(∑j∈range (J+1),(stop+j-w*q))+2*w*q*(J+1) =
   2*stop*(J+1)+J*(J+1):=by
 have move (j:ℕ):stop+j-w*q=(stop-w*q)+j:=by omega
 simp_rw [move]
 rw[sum_add_distrib,sum_const,card_range,smul_eq_mul]
 have hs:=sum_range_id_mul_two (J+1)
 rw[Nat.add_sub_cancel] at hs
 have ht:=Nat.sub_add_cancel akE
 nlinarith only[hs,congrArg (fun x=>2*(J+1)*x) ht]
private theorem mIU(stop n w:ℕ)(akE:w*n≤ stop):
  6*(∑q∈range (n+1), ∑j∈range (q+1),(stop+j-w*q))+2*w*n*(n+1)*(n+2) =
   3*stop*(n+1)*(n+2)+n*(n+1)*(n+2):=by
 induction n with
 | zero=>simp;ring
 | succ n ih=>
  rw[sum_range_succ]
  have prev:=ih ((Nat.mul_le_mul_left w (Nat.le_succ n)).trans akE)
  have row:=mIN stop (n+1) (n+1) w akE
  nlinarith only[prev,congrArg (3*·) row]
private theorem mIT(stop n w:ℕ)(akE:w*n≤ stop):
  (∑q∈range (n+1), ∑j∈range (q+1),(stop+j-w*q))=mIS stop n w:=by
 have eq:=mIU stop n w akE
 unfold mIS
 dsimp only
 rw[show 2*w*(n*(n+1)*(n+2))=2*w*n*(n+1)*(n+2) by ring, ←eq,
  Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide:0<6)]
private theorem mIR(stop n count J w:ℕ)(akE:w*(n+count)≤ stop):
  2*(∑i∈range count, ∑j∈range (J+1),(stop+j-w*(n+1+i)))+
   w*(J+1)*(2*n+count+1)*count=count*(2*stop*(J+1)+J*(J+1)):=by
 induction count with
 | zero=>simp
 | succ count ih=>
  rw[sum_range_succ]
  have prev:=ih ((Nat.mul_le_mul_left w (Nat.add_le_add_left (Nat.le_succ count) n)).trans akE)
  have flip:n+(count+1)=n+1+count:=by omega
  have row:=mIN stop (n+1+count) J w (flip ▸ akE)
  nlinarith only[prev,row]
private theorem aen(stop n r J w:ℕ)(nr:n≤r)(akE:w*r≤ stop):
  (∑q∈Ico (n+1) (r+1), ∑j∈range (J+1),(stop+j-w*q)) =
   mIQ stop n r J w:=by
 rw[sum_Ico_eq_sum_range,show r+1-(n+1)=r-n by omega]
 have live':w*(n+(r-n))≤ stop:=by rwa[Nat.add_sub_of_le nr]
 have eq:=mIR stop n (r-n) J w live'
 have h:=(show 2*n+(r-n)+1=r+n+1 by omega)
 rw[h] at eq
 unfold mIQ
 dsimp only
 rw[←eq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide:0<2)]
private theorem mIL(J gap:ℕ):
  2*(∑j∈range (J+1),(j-gap))=(J-gap)*(J-gap+1):=by
 induction J with
 | zero=>simp
 | succ J ih=>
  rw[sum_range_succ,Nat.mul_add,ih]
  by_cases h:gap≤J
  · rw[show J+1-gap=J-gap+1 by omega]
    ring
  · rw[show J-gap=0 by omega,show J+1-gap=0 by omega]
private theorem mIK(stop q J w:ℕ)(axZ:stop≤w*q):
  (∑j∈range (J+1),(stop+j-w*q)) =
   (J-(w*q-stop))*(J-(w*q-stop)+1)/2:=by
 have move (j:ℕ):stop+j-w*q=j-(w*q-stop):=by omega
 simp_rw [move]
 rw[←mIL,Nat.mul_div_cancel_left _ (by decide:0<2)]
theorem mIW(stop B J w:ℕ)(narrow:J<w):
  volume stop B J w= ∑W∈range stop,(mHB B J w W).card:=by
 classical
 have hw:0<w:=by omega
 rw[mII stop B J w hw]
 by_cases z:stop=0
 · subst stop
   rw[volume,ite_eq_left rfl]
   symm
   apply sum_eq_zero
   intro q _
   apply sum_eq_zero
   intro j hj
   have jle:j≤q:=(Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)
   have qle:=Nat.mul_le_mul_right q (show 1≤w from hw)
   omega
 rw[volume,ite_eq_right z]
 dsimp only
 let last:=min B ((stop-1)/w)
 let n:=min last J
 let grade (q:ℕ):= ∑j∈range (min q J+1),(stop+j-w*q)
 have lB:last≤B:=min_le_left _ _
 have nl:n≤last:=min_le_left _ _
 have nJ:n≤J:=min_le_right _ _
 have akE:w*last≤ stop:=by
  have h:=(Nat.le_div_iff_mul_le hw).mp (show last≤(stop-1)/w from min_le_right _ _)
  rw[Nat.mul_comm last w] at h
  omega
 have complete:(∑q∈range (last+1),grade q) =
   mIS stop n w+mIQ stop n last J w:=by
  rw[←sum_range_add_sum_Ico grade (Nat.succ_le_succ nl)]
  congr 1
  · rw[←mIT stop n w ((Nat.mul_le_mul_left w nl).trans akE)]
    apply sum_congr rfl
    intro q hq
    unfold grade
    rw[min_eq_left ((Nat.lt_succ_iff.mp (mem_range.mp hq)).trans nJ)]
  · rw[←aen stop n last J w nl akE]
    apply sum_congr rfl
    intro q hq
    have jle:J≤q:=by
     have lo:=(mem_Ico.mp hq).1
     have hi:=(mem_Ico.mp hq).2
     dsimp only[n] at lo
     omega
    unfold grade
    rw[min_eq_right jle]
 change mIS stop n w+mIQ stop n last J w+
  (if last<B then
   (min (last+1) J-(w*(last+1)-stop))*(min (last+1) J-(w*(last+1)-stop)+1)/2
  else 0)= ∑q∈range (B+1),grade q
 rw[←sum_range_add_sum_Ico grade (Nat.succ_le_succ lB),complete]
 congr 1
 by_cases more:last<B
 · rw[ite_eq_left more]
   have exactLast:last=(stop-1)/w:=by
    dsimp only[last] at more ⊢
    omega
   have axZ:stop≤w*(last+1):=by
    have h:=(Nat.div_lt_iff_lt_mul hw).mp (show(stop-1)/w<last+1 by omega)
    rw[Nat.mul_comm (last+1) w] at h
    omega
   rw[sum_eq_single (last+1)]
   · exact(mIK _ _ _ _ axZ).symm
   · intro q hq ne
     have lo:=(mem_Ico.mp hq).1
     have aKV:=Nat.mul_le_mul_left w (show last+2≤q by omega)
     rw[show last+2=(last+1)+1 by omega,Nat.mul_add,Nat.mul_one] at aKV
     apply sum_eq_zero
     intro j hj
     have jle:=(Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_right q J)
     omega
   · intro notMem
     exact(notMem (mem_Ico.mpr ⟨le_rfl,Nat.succ_lt_succ more⟩)).elim
 · rw[ite_eq_right more,show last=B by omega,Ico_self,sum_empty]
theorem mIV(s:Shape)(stop w:ℕ)(narrow:s.J<w):
  volume stop s.B s.J w=lGd s (fun q j=>stop+j-w*q):=by
 exact(mIW stop s.B s.J w narrow).trans (mII stop s.B s.J w (by omega))
end lBH.mIB
end Merged_R6966ProofHelperWindowPrefix
end Merged_R6966ProofHelperWindowPrefix
section Merged_R6966ProofHelperWindowCertificate
section Merged_R6966ProofHelperWindowGrouping
namespace lBH.mIA
open Finset
open a6C (Shape)
open mIB (volume)
open mHs (mHB)
set_option maxHeartbeats 850000
def mIO(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>mIO f n+f n
theorem mIP(f:ℕ→ℕ)(n:ℕ):
  mIO f n= ∑k∈range n,f k:=by
 induction n with
 | zero=>simp[mIO]
 | succ n ih=>rw[mIO,ih,sum_range_succ]
end lBH.mIA
end Merged_R6966ProofHelperWindowGrouping
end Merged_R6966ProofHelperWindowCertificate
section Merged_R6960FreeSource6960
section Merged_R6960FreeSource
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace fAU.mIz
open Finset
open a6C (Shape FX L lGd triangle slots)
open dZW (dZ0 dZR l4p)
open mnl (mnj aDc)
open mn8 (kept)
open mru (mr8 mrL)
def mIM(s:Shape)(A h r:ℕ):ℕ:=
 triangle s.U*lGd s (fun q j=>mr8 s A h r+j-q*(131071-h))
theorem mIH(s:Shape)(A h r:ℕ)(hk:1≤131071-h):
  mru.aaK s A h r (s.J+1) 0 0=mIM s A h r:=by
 unfold mru.aaK mIM lGd
 simp only[mul_sum]
 apply sum_congr rfl
 intro q _
 apply sum_congr rfl
 intro j hj
 have hj':=Nat.le_of_lt_succ (mem_range.mp hj)
 have hjs:j<s.J+1:=Nat.lt_succ_of_le (hj'.trans (min_le_right _ _))
 have hjq:j≤q:=hj'.trans (min_le_left _ _)
 have hweight:j≤q*(131071-h):=hjq.trans (by
  simpa using Nat.mul_le_mul_left q hk)
 have amP:s.m*A+j-q*(131071-h)-2*h*r=mr8 s A h r+j-q*(131071-h):=by
  unfold mr8
  omega
 simp[mru.mr1,mru.msV,Nat.div_eq_of_lt hjs,
  kept,slots,amP]
theorem mIC(t:mnj)(A h r:ℕ)(width:mrL t A h r):
  (mr8 t.shape A h r-1)+2*h*r<t.shape.m*A:=by
 change t.shape.B*(131071-h)<t.shape.m*A-2*h*r at width
 unfold mr8
 omega
theorem mIJ{h:ℕ}{D:dZ0 h}(Crt:dZR D)(word:K1.I→ L)
  (t:mnj)(A r:ℕ)(hh:0<h)(hk:h≤131070)(checked:mn9.mnS t)
  (width:mrL t A h r)(positive:aDc h t< mIM t.shape A h r):
  ∃P∈l4p Crt word t.shape (mr8 t.shape A h r-1),P≠0:=by
 let N:=mr8 t.shape A h r
 have hw:t.shape.B*(131071-h)<N:=width
 have hs:N-1+1=N:=by omega
 have floor:=mru.mr6 Crt word t hh hk checked.nodes checked.moment.1
  checked.moment.2 (N-1) (by
   intro q hq j _
   rw[hs]
   exact(Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j)))
 unfold dZW.l6y at floor
 rw[hs] at floor
 have hf:mIM t.shape A h r≤aDc h t +
   ∑W∈range N,Module.finrank FX (l4p Crt word t.shape W):=floor
 exact mru.msU Crt word t.shape N (by omega)
end fAU.mIz
end Merged_R6960FreeSource
end Merged_R6960FreeSource6960
section Merged_R6966ProofFarSourceArithmetic
namespace lBH.mIy
open Finset
open a6C (Shape slots)
open mdp (miU)
open fAU.mru (ms8 mrY mrX msy bhu mrL)
open mIB (volume mIV)
open mIA (mIO mIP)
set_option maxHeartbeats 1000000
def mID(s:Shape)(A h r d c v δ i:ℕ):ℕ:=
 let j:=(i+δ)*d
 let used:=(i+δ)*c
 let step:=131071-h
 if j≤s.J∧used+j≤s.B then
  slots s.U ((i+δ)*v)*
   volume (s.m*A-2*h*(r+i)-(step-1)*j) (s.B-used-j) (s.J-j) step
 else 0
theorem mIE(s:Shape)(A h r d c v δ i:ℕ)(narrow:s.J<131071-h):
  mID s A h r d c v δ i=ms8 s A h r d c v δ i:=by
 unfold mID ms8
 dsimp only
 rw[mn6.moP]
 simp_rw [mrX]
 let j:=(i+δ)*d
 let used:=(i+δ)*c
 let step:=131071-h
 let stop:=s.m*A-2*h*(r+i)-(step-1)*j
 let B:=s.B-used-j
 let J:=s.J-j
 let box:Shape:=⟨s.m,B,J,s.U⟩
 change (if j≤s.J∧used+j≤s.B then slots s.U ((i+δ)*v)*volume stop B J step else 0) =
  slots s.U ((i+δ)*v)*
   ∑a∈range (s.J+1-j), ∑q∈Ico (j+a) (s.B+1-used),
    (s.m*A+(j+a)-q*step-2*h*(r+i))
 by_cases agE:j≤s.J∧used+j≤s.B
 · rw[ite_eq_left agE]
   have nw:box.J<step:=(Nat.sub_le _ _).trans_lt narrow
   rw[show volume stop B J step=_ from mIV box stop step nw,
    ←miU box,show s.J+1-j=J+1 by dsimp only[J];omega]
   congr 1
   apply sum_congr rfl
   intro a _
   rw[sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
   have lengths:s.B+1-used-(j+a)=B+1-a:=by dsimp only[B];omega
   rw[lengths]
   apply sum_congr rfl
   intro t _
   have pos:1≤step:=(Nat.zero_le _).trans_lt narrow
   have fixed:(step-1)*j+j=j*step:=by
    have eq:=congrArg (·*j) (Nat.sub_add_cancel pos:step-1+1=step)
    rwa[Nat.add_mul,Nat.one_mul,Nat.mul_comm step j] at eq
   have jXG:a≤(a+t)*step:=by
    exact(Nat.le_add_right a t).trans (by
     simpa only[Nat.mul_one] using Nat.mul_le_mul_left (a+t) pos)
   have product:(j+a+t)*step=j*step+(a+t)*step:=by
    rw[Nat.add_assoc,Nat.add_mul]
   change stop+a-step*(a+t)=s.m*A+(j+a)-(j+a+t)*step-2*h*(r+i)
   rw[Nat.mul_comm step (a+t),product]
   dsimp only[stop]
   omega
 · rw[ite_eq_right agE]
   symm
   apply mul_eq_zero.mpr
   right
   by_cases amB:j≤s.J
   · have aaS:s.B+1-used≤j:=by omega
     apply sum_eq_zero
     intro a _
     rw[sum_Ico_eq_sum_range,show s.B+1-used-(j+a)=0 by omega,range_zero,sum_empty]
   · rw[show s.J+1-j=0 by omega,range_zero,sum_empty]
def mIF(s:Shape)(A h r d c v δ:ℕ):ℕ:=
 mIO (mID s A h r d c v δ) (s.J/d+1)
theorem mIG(s:Shape)(A h r d c v δ:ℕ)(narrow:s.J<131071-h):
  mIF s A h r d c v δ=mrY s A h r d c v δ:=by
 unfold mIF mrY
 rw[mIP,mn6.moP]
 exact sum_congr rfl (fun i _=>mIE s A h r d c v δ i narrow)
structure Request where
 dQK:mnl.mnj
 aK5:ℕ
 slope:ℕ
 agd:ℕ
 seed:ℕ
end lBH.mIy
end Merged_R6966ProofFarSourceArithmetic
end
