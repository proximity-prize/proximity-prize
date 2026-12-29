import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaPlans76x5
import ProximityPrize.SubmissionBinaryLower.CrossPrelude76
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.CutSumF
section ProofsBetaClose62
section UnitBetaResult60
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open Polynomial ubl ubY ubY.ubN u1R
open ubQ ucB ucP udk
open ujA uby
open BetaKernel.NativeTypes ubQ.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure Fld
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:ubN} {S:ubh D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
open ucb ucg udD udj ucZ ucV ucK ucu
local notation "K" =>BinaryIRSProfile.Field
def other (D:ubN):Prop:=
 284670000000<=1000000*wfE D+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
  1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)
namespace Flat6477
theorem settle (q:ℕ) (hq:q=1\/q=2) {t n m v E f r z:ℤ}
 (hn:0<=n) (hm:0<=m) (hv:0<=v) (hE:0<=E) (hf:0<=f) (hr:0<=r) (hz:0<=z)
 (hrm:r<=f) (hrn:r<=m) (hmark:f<=m+E) (hfhi:f<=45000)
 (hgeo:2097176+16*v+E<=8*t+12*n+7*m) (hsites:2*E<=t+z)
 (hshort:1000*t+1278*(2*n+m)<=317445000+1210*v) (hev:E+3*v<=285962)
 (hno:1000000*t+2284487*n+1142110*m-1125920*v-108072*z<=284669999999)
 (route:Routes t n m v E f r z) {P:Prop}
 (useO:uADO.wct q t n m v E f r z->P)
 (useD:uADd.wct q t n m v E f r z->P)
 (useX:uARX.wct q t n m v E f r z->P)
 (uselow:t+4*n+2*m-2*v<=265920->uADfLow76.wct q t n m v E f r z->P)
 (usemid:t+4*n+2*m-2*v<=285920->uADfMid76.wct q t n m v E f r z->P)
 (usec10:t+4*n+2*m-2*v<=293920->uADfFour1076.wct q t n m v E f r z->P)
 (usec11:t+4*n+2*m-2*v<=293920->uADfFour1176.wct q t n m v E f r z->P)
 (useC:uADfOldcapcommon076.wct q t n m v E f r z->P)
 (usehigh:uADfFourstronghigh076.wct q t n m v E f r z->P)
 (usedr0:t+4*n+2*m-2*v<=300920->E<=8000->uADfFourstrongdenrefund076.wct q t n m v E f r z->P)
 (usedr1:t+4*n+2*m-2*v<=300920->uADfFourstrongdenrefund176.wct q t n m v E f r z->P)
 (usedr3:t+4*n+2*m-2*v<=308920->E<=8000->uADfFourstrongdenrefund376.wct q t n m v E f r z->P)
 (usedr4:t+4*n+2*m-2*v<=308920->uADfFourstrongdenrefund476.wct q t n m v E f r z->P)
 (usedr6:t+4*n+2*m-2*v<=317220->E<=8000->uADfFourstrongdenrefund676.wct q t n m v E f r z->P)
 (usedr7:t+4*n+2*m-2*v<=317220->uADfFourstrongdenrefund776.wct q t n m v E f r z->P)
 (usee0:t+4*n+2*m-2*v<=285920->E<=8000->uADfEarlydirectrefund076.wct q t n m v E f r z->P)
 (usee1:t+4*n+2*m-2*v<=285920->uADfEarlydirectrefund376.wct q t n m v E f r z->P)
 (usee2:t+4*n+2*m-2*v<=285920->uADfEarlynewdirectrefund076.wct q t n m v E f r z->P)
 (usee3:t+4*n+2*m-2*v<=300920->uADfEarlynewdirectrefund176.wct q t n m v E f r z->P)
 (usee4:t+4*n+2*m-2*v<=317220->uADfEarlynewdirectrefund276.wct q t n m v E f r z->P)
 (usee5:t+4*n+2*m-2*v<=317220->uADfEarlynewdirectrefund376.wct q t n m v E f r z->P)
 (usee6:uADfEarlynewdirecthigh476.wct q t n m v E f r z->P):P:=by
 rcases route with common|o|d|x
 ·have qs:rowQ4Paid t n m v E f r z\/rowQ1Paid t n m v E f r z\/rowQ2Paid t n m v E f r z:=by
   rcases common with h|h|h|h
   ·exact Or.inl h
   ·exact Or.inr (Or.inl h)
   ·unfold rowQEPaid at h
    exfalso
    linarith only[h,hno,hn,hm,hv,hz]
   exact Or.inr (Or.inr h)
  by_cases hsmall:t+4*n+2*m-2*v<=265920
  ·rcases qs with paid|paid|paid
   ·exact uselow hsmall (uADfLow76.passQ4 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hE hf hmark hrn hgeo hno paid.1 hsmall)
   ·exact uselow hsmall (uADfLow76.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hE hf hr hgeo hno paid)
   ·exact uselow hsmall (uADfLow76.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hE hf hr hgeo hno paid)
  by_cases hcap:45000<=f
  ·rcases qs with paid|paid|paid
   ·exact useC (uADfOldcapcommon076.passQ4 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hE hr hz hmark hrm hrn hno paid.1 hcap)
   ·exact useC (uADfOldcapcommon076.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hr hmark hgeo hno paid hcap)
   ·exact useC (uADfOldcapcommon076.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hE hr hz hmark hgeo hno paid hcap)
  have hg0:265920<=t+4*n+2*m-2*v:=by omega
  rcases qs with four|early
  ·have paid:=four.2 (by omega)
   by_cases hm0:t+4*n+2*m-2*v<=285920
   ·have hgh:=hm0
    exact usemid hm0 (uADfMid76.passmid q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hE hf hr hmark hrn hno hgh paid)
   have h50:285920<=t+4*n+2*m-2*v:=by omega
   by_cases hex:45000<=E
   ·have hgl:=h50
    have hel:=hex
    exact usehigh (uADfFourstronghigh076.passexc q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hr hz hfhi hrn hno hgl hel paid)
   by_cases hm1:t+4*n+2*m-2*v<=293920
   ·by_cases hth:z<=75000
    ·have hgl:=h50
     exact usec10 hm1 (uADfFour1076.passc10 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hE hf hr hz hrn hno hgl hth paid)
    have hgh:=hm1
    have htl:75000<=z:=by omega
    exact usec11 hm1 (uADfFour1176.passc11 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hE hf hr hmark hrn hno hgh htl paid)
   by_cases c0:t+4*n+2*m-2*v<=300920
   ·have hgl:293920<=t+4*n+2*m-2*v:=by omega
    have hgh:=c0
    by_cases heh:E<=8000
    ·exact usedr0 c0 heh (uADfFourstrongdenrefund076.passdr0 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hE hr hz hmark hrn hno hgl paid)
    have hel:8000<=E:=by omega
    exact usedr1 c0 (uADfFourstrongdenrefund176.passdr1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hr hz hmark hrn hno hgh hel paid)
   by_cases c3:t+4*n+2*m-2*v<=308920
   ·have hgl:300920<=t+4*n+2*m-2*v:=by omega
    have hgh:=c3
    by_cases heh:E<=8000
    ·exact usedr3 c3 heh (uADfFourstrongdenrefund376.passdr3 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hE hf hr hz hmark hrn hno hgl paid)
    have hel:8000<=E:=by omega
    exact usedr4 c3 (uADfFourstrongdenrefund476.passdr4 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hz hmark hrn hno hgl hel paid)
   by_cases c6:t+4*n+2*m-2*v<=317220
   ·have hgl:308920<=t+4*n+2*m-2*v:=by omega
    have hgh:=c6
    by_cases heh:E<=8000
    ·exact usedr6 c6 heh (uADfFourstrongdenrefund676.passdr6 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hE hz hmark hrn hno hgl paid)
    have hel:8000<=E:=by omega
    exact usedr7 c6 (uADfFourstrongdenrefund776.passdr7 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hz hmark hfhi hrn hno hgl hel paid)
   have hgl:317220<=t+4*n+2*m-2*v:=by omega
   exact usehigh (uADfFourstronghigh076.passhigh q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hE hz hmark hfhi hrm hrn hno hgl paid)
  by_cases c50:t+4*n+2*m-2*v<=285920
  ·have hgl:=hg0
   have hgh:=c50
   by_cases heh:E<=8000
   ·rcases early with paid|paid
    ·exact usee0 c50 heh (uADfEarlydirectrefund076.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hE hf hr hgeo hno hgl heh paid)
    exact usee0 c50 heh (uADfEarlydirectrefund076.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hE hf hr hz hno hgl hgh paid)
   by_cases hel:45000<=E
   ·rcases early with paid|paid
    ·exact usee1 c50 (uADfEarlydirectrefund376.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hr hgeo hno hel paid)
    exact usee1 c50 (uADfEarlydirectrefund376.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hf hr hgeo hno hel paid)
   have hel:8000<=E:=by omega
   rcases early with paid|paid
   ·exact usee2 c50 (uADfEarlynewdirectrefund076.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hf hr hgeo hno hgl hel paid)
   exact usee2 c50 (uADfEarlynewdirectrefund076.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hf hr hz hno hgl hel paid)
  by_cases c81:t+4*n+2*m-2*v<=317220
  ·have hgl:285920<=t+4*n+2*m-2*v:=by omega
   by_cases hel:45000<=E
   ·rcases early with paid|paid
    ·exact usee5 c81 (uADfEarlynewdirectrefund376.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hf hr hz hgeo hno hgl hel paid)
    exact usee5 c81 (uADfEarlynewdirectrefund376.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hf hr hz hno hgl hel paid)
   by_cases c65:t+4*n+2*m-2*v<=300920
   ·rcases early with paid|paid
    ·exact usee3 c65 (uADfEarlynewdirectrefund176.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hE hf hr hgeo hno hgl paid)
    exact usee3 c65 (uADfEarlynewdirectrefund176.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hE hf hr hz hno hgl paid)
   have hgl:300920<=t+4*n+2*m-2*v:=by omega
   rcases early with paid|paid
   ·exact usee4 c81 (uADfEarlynewdirectrefund276.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hE hf hr hgeo hno hgl paid)
   exact usee4 c81 (uADfEarlynewdirectrefund276.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hv hE hf hr hz hno hgl paid)
  have hgl:317220<=t+4*n+2*m-2*v:=by omega
  rcases early with paid|paid
  ·exact usee6 (uADfEarlynewdirecthigh476.passQ1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hE hz hgeo hno hgl paid)
  exact usee6 (uADfEarlynewdirecthigh476.passQ2 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hE hf hr hz hno hgl paid)
 ·rcases o with paid|paid
  ·exact useO (uADO.passO4_012_strong0 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hrm hrn hsites hno hev hshort paid)
  ·exact useO (uADO.passO4_012_strong1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hrm hrn hsites hno hev hshort paid)
 ·rcases d with paid|paid|paid|paid|paid|paid
  ·exact useD (uADd.passD8_01234_strong0 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hfhi hrm hrn hgeo hsites hno paid)
  ·exact useD (uADd.passD8_01234_strong1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hfhi hrm hrn hgeo hsites hno paid)
  ·exact useD (uADd.passD16_34_strong0 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hfhi hrn hgeo hsites hno paid)
  ·exact useD (uADd.passD16_34_strong1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hfhi hrn hgeo hsites hno paid)
  ·exact useD (uADd.passD16_012_zero0 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hfhi hrn hgeo hsites hno paid)
  ·exact useD (uADd.passD16_012_zero1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hmark hfhi hrn hgeo hsites hno paid)
 ·rcases x with paid|paid|paid|paid
  ·exact useX (uARX.passX32_34_zero0 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hmark hfhi hrm hrn hgeo hsites hno paid)
  ·exact useX (uARX.passX32_4_zero1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hfhi hrm hrn hgeo hsites hno hev paid)
  ·exact useX (uARX.passX64_3_zero1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hv hf hfhi hrm hrn hgeo hsites hno hev paid)
  ·exact useX (uARX.passX32_3_node1 q hq (t:=t) (n:=n) (m:=m) (v:=v) (E:=E) (f:=f) (r:=r) (z:=z) hn hm hf hfhi hrm hrn hgeo hsites hno hev paid)
end Flat6477
open Flat6477
theorem choose (F:wdt data) (G:wfO D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) {f r₄:ℕ}
 (b1:J.card<=(if F.j<=2 then 2 else 1)*f)
 (b2:J₄.card<=(if F.j<=2 then 2 else 1)*r₄)
 (uncapped:f<45000->J.card<=f/\J₄.card<=r₄):
 2097176+16*(D.n3:ℤ)+(ujU D).card<=8*wfE D+12*(D.n0:ℤ)+7*(D.n1:ℤ)/\
 2*((ujU D).card:ℤ)<=wfE D+(denominator (D.gj 2)).natDegree/\
 Routes (wfE D) D.n0 D.n1 D.n3 (ujU D).card f r₄ (denominator (D.gj 2)).natDegree:=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 obtain ⟨R,H,hY,S₀,U,C,B,Yn,b,lead,nodes,bill⟩:=zq0 F T c G M p0 m21
 refine ⟨geometry b bill,(wqh data G p0 m21).trans (add_le_add_left lead _),?_⟩
 apply selectRoute (k:=F.j) (l:=T.j) b lead T.cap nodes bill
 ·clear *- b1;split_ifs at * <;>omega
 ·clear *- b2;split_ifs at * <;>omega
 ·clear *- uncapped;omega
end ProximityPrize.SubmissionBinaryLower.ufn.J60
end UnitBetaResult60
section UnitBetaClose62
section
namespace ProximityPrize.SubmissionBinaryLower.ufn
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucV ucZ ucK ubY ubQ
open ucb udR uby
open udD (G_val)
open udj (three)
open ucg (count ueQ)
open ucu (exceptionalCount)
open BetaKernel.NativeTypes
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "Fld" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
private theorem uAhy {D:ubN} {p Q r:Fld[X]}
 (G:wfO D p Q r) (T:Finset I) (wf:D.W_F<=5634299+T.card)
 (ht:∀ i∈T,1<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
 (J:Finset I) (sep:Disjoint J T) (b:ℕ)
 (many:∀ i∈J,b<=Q.rootMultiplicity (BinaryIRSProfile.domain i)):J.card*b<=1440000:=by
 have limits:=uj9 Q ((J∪T).map BinaryIRSProfile.domain)
 rw[Finset.sum_map,Finset.sum_union sep] at limits
 have low:=Finset.sum_le_sum (s:=J) (fun i hi=>many i hi)
 have high:=Finset.sum_le_sum (s:=T) (fun i hi=>ht i hi)
 rw[Finset.sum_const,nsmul_eq_mul] at low high
 have points:=le_trans (Nat.add_le_add low high) limits
 simp only[Nat.cast_id,mul_one] at points
 have qdeg:2*Q.natDegree<=(D.gj 2).natDegree+(D.gj 1).natDegree:=by
  rw[<- natDegree_pow,G.qSquare]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 have f2:=D.uh3 2
 have f1:=D.uh3 1
 change (D.gj 2).natDegree<=D.W_F+1-5242875 at f2
 change (D.gj 1).natDegree<=D.W_F+1-3145725 at f1
 omega
theorem zjl {u₀ u₁:I->Fld} {q:ℕ} (f:Model u₀ u₁ q)
 {J J₄:Finset I} (sub:J⊆umK f) (sub₄:J₄⊆utI f) (small:(uhD f).card<45000):
 J.card<=(uhD f).card/\J₄.card<=(uh6 f).card:=by
 have eq:(uhD f).card=(umK f).card:=by
  rw[u2x] at small ⊢
  omega
 have subT:utI f⊆umK f:=fun i hi=>
  Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 have xkO:(utI f).card<=45000:=(Finset.card_le_card subT).trans
  (eq ▸ Nat.le_of_lt small)
 have c:=uDit (f:=f)
 rw[min_eq_right xkO] at c
 exact ⟨(Finset.card_le_card sub).trans eq.ge,(Finset.card_le_card sub₄).trans c⟩
theorem zYV {u₀ u₁:I->Fld} {q:ℕ} {f:Model u₀ u₁ q}
 {x:Fld} {P:Fld[X]} {Az:Finset I} (d:NativeAt f x P Az):
 (uhD f).card<=count f.k 1+exceptionalCount f:=by
 have side₂:(udc f).card<=ucu.nativeExceptional d.D:=by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hk,he,_⟩:=ukj.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
   d.orders.symm ▸ hk,(d.slopeFibre i).mpr he⟩
 have side₁:(wel f).card<=count f.k 1:=by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp hi).1⟩
 have joined:(umK f).card<=(udc f).card+(wel f).card:=
  Finset.card_union_le _ _
 rw[<-ucu.uss d] at side₂
 have sub:=Finset.card_le_card (u2y (f:=f))
 omega
theorem ztT {u₀ u₁:I->Fld} {q:ℕ} (f:Model u₀ u₁ q):
 (uh6 f).card<=count f.k 1:=by
 apply Finset.card_le_card
 intro i hi
 have ho:i∈wel f:=(Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).1
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(uir.mp ho).1⟩
set_option maxHeartbeats 6500000 in
theorem uBVA {u₀ u₁:I->Fld} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q)
 (wfLo:5242874<=f.WF) (wfHi:f.WF<=5669874) (height:mixed q f.F<=42*q)
 (cap: ∀ i,f.k i<=3)
 (sh69:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317445000+1210*count f.k 3)
 (middle38:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=323000000+1145*count f.k 3)
 (ev38:exceptionalCount f+3*(three f).card<=285962)
 (den:Fld[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
 (S:Finset Fld) (P:Fld->Fld[X]) (Az:Fld->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<85001)
 {z:Fld} (d:NativeAt f z (P z) (Az z))
 (s:ubh d.D) (p0:s.P0=0) (m21:s.M21≠0)
 {p Q r:Fld[X]} (data:NativeFlatBetaData s p Q r) (G:wfO d.D p Q r)
 (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree) (no:¬J60.other d.D):
 FamilyPayment u₀ u₁ q S P Az
  (0x526f1e874dd20000*q-500000000*q-escapeReserve q-wcl q):=by
 have capD: ∀ i,d.D.k i<=3:=fun i=>d.orders.symm ▸ cap i
 have sc:=ueQ d cap
 have hwt:wfE d.D=(f.WF:ℤ)-5242874:=by
  unfold wfE;rw[d.weight]
 have hn0_eq:(d.D.n0:ℤ)=(count f.k 0:ℤ):=by exact_mod_cast sc.1
 have hn1_eq:(d.D.n1:ℤ)=(count f.k 1:ℤ):=by exact_mod_cast sc.2.1
 have hn3_eq:(d.D.n3:ℤ)=(count f.k 3:ℤ):=by exact_mod_cast sc.2.2.2
 have hthree_eq:(three f).card=count f.k 3:=rfl
 obtain ⟨F⟩:=uCaf data
 let threshold:=if F.j<=2 then 16 else 32
 let chosen (U:Finset I):Finset I:=U.filter (fun i=>threshold<=Q.rootMultiplicity (BinaryIRSProfile.domain i))
 let J:=chosen (umK f)
 let J₄:=chosen (utI f)
 have threeQ (i:I) (hi:i∈three f):1<=Q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have k:d.D.k i=3:=by rw[d.orders];exact (Finset.mem_filter.mp hi).2
  obtain ⟨_,_,_,_,row,high,_,_⟩:=jRS data i ((capD i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
  have y:=row.source_order
  have h:=high k
  have w:=row.wronskian_order
  clear*-y h w;split_ifs at y<;>omega
 have w:d.D.W_F<=5634299+(three f).card:=by
  rw[d.weight,hthree_eq]
  have u:=ev38;rw[hthree_eq] at u;clear*-middle38 u;omega
 have budget (U:Finset I) (subU:U⊆umK f):
  (chosen U).card<=(if F.j<=2 then 2 else 1)*min 45000 U.card:=by
  have sub:(chosen U).card<=U.card:=Finset.card_le_card (Finset.filter_subset _ _)
  have sep:Disjoint (chosen U) (three f):=by
   refine Finset.disjoint_left.mpr ?_
   intro i hi ht
   have k:f.k i=3:=(Finset.mem_filter.mp ht).2
   rcases Finset.mem_union.mp (subU (Finset.mem_filter.mp hi).1) with a|a
   ·exact (by decide:(2:ℕ)≠3) ((ukj.mp a).1.symm.trans k)
   exact (by decide:(1:ℕ)≠3) ((uir.mp a).1.symm.trans k)
  have few:=uAhy G (three f) w threeQ (chosen U) sep threshold (fun i h=>(Finset.mem_filter.mp h).2)
  unfold threshold at few
  clear*-few sub;split_ifs at *<;>omega
 have b1:J.card<=(if F.j<=2 then 2 else 1)*(uhD f).card:=by
  rw[u2x];exact budget _ (Finset.Subset.refl _)
 have b2:J₄.card<=(if F.j<=2 then 2 else 1)*(uh6 f).card:=
  (budget (utI f) (fun _ h=>Finset.mem_union_right _ (Finset.mem_filter.mp h).1)).trans
   (Nat.mul_le_mul_left _ uDit)
 have M:J60.Marks F J J₄:=by
  refine ⟨capD,d.primitiveFibre,?_,?_⟩
  ·intro i k b t
   refine Finset.mem_filter.mpr ⟨?_,t⟩
   rcases k with ⟨k,a⟩|⟨k,a⟩
   ·exact Finset.mem_union_right _ (uAzw d i k G.middle a (by clear*-b;omega))
   ·exact Finset.mem_union_left _ (uAzx d i k G.middle a b)
  exact fun i k a b t c=>Finset.mem_filter.mpr ⟨hit54 d i k G.middle a b c,t⟩
 have single (small:(uhD f).card<45000):J.card<=(uhD f).card/\J₄.card<=(uh6 f).card:=
  zjl f (Finset.filter_subset _ _) (Finset.filter_subset _ _) small
 obtain ⟨geo,sites,raw⟩:=J60.choose F G M p0 m21 b1 b2 single
 have exc:(ujU d.D).card=exceptionalCount f:=by
  rw[urY,ucu.uss d]
  rfl
 rw[hwt,hn0_eq,hn1_eq,hn3_eq,exc] at geo
 rw[hwt,stable,exc] at sites
 rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable,exc] at raw
 unfold J60.other at no
 rw[hwt,hn0_eq,hn1_eq,hn3_eq,stable] at no
 let t:ℤ:=(f.WF:ℤ)-5242874
 let n:ℤ:=count f.k 0
 let m:ℤ:=count f.k 1
 let v:ℤ:=count f.k 3
 let E:ℤ:=exceptionalCount f
 let gapMax:=t+4*n+2*m-2*v-235920
 have noPay:1000000*t+2284487*n+1142110*m-1125920*v-108072*den.natDegree<=284669999999:=by
  dsimp only[t,n,m,v];clear *- no;omega
 have short:1000*t+1278*(2*n+m)<=317445000+1210*v:=by
  dsimp only[t,n,m,v];clear *- wfLo sh69;omega
 have ev:E+3*v<=285962:=by
  dsimp only[E,v];clear *- ev38 hthree_eq;omega
 have hmarks:((uhD f).card:ℤ)<=m+E:=by
  have aux:=Int.ofNat_le.mpr (zYV d)
  simpa only[m,E,Nat.cast_add] using aux
 have fourth:((uh6 f).card:ℤ)<=m:=Int.ofNat_le.mpr (ztT f)
 have hsz:((uhD f).card:ℤ)<=45000:=Int.ofNat_le.mpr (by rw[u2x];exact min_le_left _ _)
 have realGap (x:Fld) (hx:x∈S):G_val f.WF f.k (Az x)<=gapMax:=by
  obtain ⟨e⟩:=native x hx
  exact J60.xuC e cap (e.fitSet ▸ e.D.hAz_card)
 have markedGap (x:Fld) (hx:x∈S):
  G_val f.WF f.k (Az x)+2*((uhD f).card:ℤ)-2*((Az x∩uhD f).card:ℤ)<=gapMax+2*E:=by
  obtain ⟨e⟩:=native x hx
  exact zrX e cap (e.fitSet ▸ e.D.hAz_card)
 have creditAt {w d limit:ℤ} (hd:0<=d) (hw:d<=w)
  (hg:gapMax<=limit) (he:E<=8000) (x:Fld) (hx:x∈S):
  w*G_val f.WF f.k (Az x)+2*d*(((uhD f).card:ℤ)-(Az x∩uhD f).card)<=w*limit+2*d*8000:=by
  have ag:=(realGap x hx).trans hg
  have jg:=markedGap x hx
  have joined:G_val f.WF f.k (Az x)+2*(((uhD f).card:ℤ)-(Az x∩uhD f).card)<=limit+2*8000:=by
   linarith only[jg,hg,he]
  have h:=zbT ag joined hd hw
  convert h using 1
  ring
 have fullAt {w d limit:ℤ} (hd:0<=d) (hw:0<=w)
  (hg:gapMax<=limit) (x:Fld) (hx:x∈S):
  w*G_val f.WF f.k (Az x)+2*d*(((uhD f).card:ℤ)-(Az x∩uhD f).card)<=w*limit+2*d*45000:=by
  have ag:=(realGap x hx).trans hg
  exact add_le_add (mul_le_mul_of_nonneg_left ag hw)
   (mul_le_mul_of_nonneg_left ((sub_le_self _ (Int.natCast_nonneg _)).trans hsz) (by omega))
 refine J60.Flat6477.settle q hq (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left))
  fourth hmarks hsz geo sites short ev noPay raw
  ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·intro pay
  exact uADO.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   gap (uADO.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro pay
  exact uADd.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   gap (uADd.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro pay
  exact uARX.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   gap (uARX.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=30000:=by unfold gapMax;clear *- gl;omega
  exact uADfLow76.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fun x hx=>lt_of_le_of_lt ((realGap x hx).trans hg) (by decide)) (uADfLow76.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=50000:=by unfold gapMax;clear *- gl;omega
  exact uADfMid76.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fun x hx=>lt_of_le_of_lt ((realGap x hx).trans hg) (by decide)) (uADfMid76.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=58000:=by unfold gapMax;clear *- gl;omega
  exact uADfFour1076.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fun x hx=>lt_of_le_of_lt ((realGap x hx).trans hg) (by decide)) (uADfFour1076.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=58000:=by unfold gapMax;clear *- gl;omega
  exact uADfFour1176.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fun x hx=>lt_of_le_of_lt ((realGap x hx).trans hg) (by decide)) (uADfFour1176.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro pay
  exact uADfOldcapcommon076.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   gap (uADfOldcapcommon076.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro pay
  exact uADfFourstronghigh076.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   gap (uADfFourstronghigh076.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl he pay
  have hg:gapMax<=65000:=by unfold gapMax;clear *- gl;omega
  exact uADfFourstrongdenrefund076.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (creditAt (w:=2834) (d:=133) (by decide) (by decide) hg he) (uADfFourstrongdenrefund076.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=65000:=by unfold gapMax;clear *- gl;omega
  exact uADfFourstrongdenrefund176.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fullAt (w:=2718) (d:=79) (by decide) (by decide) hg) (uADfFourstrongdenrefund176.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl he pay
  have hg:gapMax<=73000:=by unfold gapMax;clear *- gl;omega
  exact uADfFourstrongdenrefund376.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (creditAt (w:=2740) (d:=133) (by decide) (by decide) hg he) (uADfFourstrongdenrefund376.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=73000:=by unfold gapMax;clear *- gl;omega
  exact uADfFourstrongdenrefund476.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fullAt (w:=2690) (d:=111) (by decide) (by decide) hg) (uADfFourstrongdenrefund476.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl he pay
  have hg:gapMax<=81300:=by unfold gapMax;clear *- gl;omega
  exact uADfFourstrongdenrefund676.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (creditAt (w:=2636) (d:=116) (by decide) (by decide) hg he) (uADfFourstrongdenrefund676.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=81300:=by unfold gapMax;clear *- gl;omega
  exact uADfFourstrongdenrefund776.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fullAt (w:=2740) (d:=107) (by decide) (by decide) hg) (uADfFourstrongdenrefund776.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl he pay
  have hg:gapMax<=50000:=by unfold gapMax;clear *- gl;omega
  exact uADfEarlydirectrefund076.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (creditAt (w:=3172) (d:=130) (by decide) (by decide) hg he) (uADfEarlydirectrefund076.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=50000:=by unfold gapMax;clear *- gl;omega
  exact uADfEarlydirectrefund376.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fullAt (w:=3104) (d:=83) (by decide) (by decide) hg) (uADfEarlydirectrefund376.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=50000:=by unfold gapMax;clear *- gl;omega
  exact uADfEarlynewdirectrefund076.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fullAt (w:=3044) (d:=79) (by decide) (by decide) hg) (uADfEarlynewdirectrefund076.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=65000:=by unfold gapMax;clear *- gl;omega
  exact uADfEarlynewdirectrefund176.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fullAt (w:=2872) (d:=91) (by decide) (by decide) hg) (uADfEarlynewdirectrefund176.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=81300:=by unfold gapMax;clear *- gl;omega
  exact uADfEarlynewdirectrefund276.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fullAt (w:=2808) (d:=74) (by decide) (by decide) hg) (uADfEarlynewdirectrefund276.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro gl pay
  have hg:gapMax<=81300:=by unfold gapMax;clear *- gl;omega
  exact uADfEarlynewdirectrefund376.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   (fullAt (w:=2948) (d:=27) (by decide) (by decide) hg) (uADfEarlynewdirectrefund376.uzX (marks:=true) hq f wfLo height cap den red pay)
 ·intro pay
  exact uADfEarlynewdirecthigh476.uzB hq f wfLo wfHi height den red cap ev38 S P Az native
   gap (uADfEarlynewdirecthigh476.uzX (marks:=true) hq f wfLo height cap den red pay)
end ProximityPrize.SubmissionBinaryLower.ufn
end
end UnitBetaClose62
end ProofsBetaClose62
