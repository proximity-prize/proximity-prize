import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectPlans51
set_option linter.all false



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
theorem normalize44 (ct:ChartNative47 D) (tp:TInput47 D t)
  (res50:∀n:Projective47.Normal D t,Power52 D t n.G)
  (b:Projective47 D U P S r t u ix loss)
  (pair:∀i∈U,∀j∈U,i≠j→ IsCoprime t (P i*S j+P j*S i)):
  ∃V⊆U,U.card≤ V.card+4*t.natDegree ∧
   ∃ (A B:K→ K[X]) (g:K[X]),Graph47 D V A B r t u g ix loss ∧
     ∀i∈V,∃c:K[X],c≠0∧IsCoprime r c∧P i=c*A i∧S i=c*B i:=by
 obtain ⟨n⟩:=Projective47.normal47 ct tp
 obtain ⟨V,sub,sz,tm⟩:=n.trim U P S (fun i hi=>(b.base i hi).2.2.2.2.1) pair
 choose! A B d pa sb cop using fun i (hi:i∈V)=>factor47 (P i) (S i) (b.base i (sub hi)).1
 have dn (i:K) (hi:i∈V):d i≠0∧B i≠0:=by
  have h:=(b.base i (sub hi)).1
  rw[sb i hi] at h
  exact ⟨left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
 have dd (i:K) (hi:i∈V):(d i).natDegree+(B i).natDegree=r.natDegree:=by
  rw[←natDegree_mul (dn i hi).1 (dn i hi).2,←sb i hi,(b.base i (sub hi)).2.1]
 have dl (i:K) (hi:i∈V):d i∣S i:=⟨_,sb i hi⟩
 have hn (i:K) (hi:i∈V):liftH D (P i) (S i*t)=(d i)^4*liftH D (A i) (B i*t):=by
  rw[pa i hi,sb i hi,mul_assoc,hmul47]
 have cr (i:K) (hi:i∈V):IsCoprime (d i) r:=
  (b.base i (sub hi)).2.2.2.2.2.of_isCoprime_of_dvd_left (dl i hi)
 refine ⟨V,sub,sz,A,B,n.G,?_,fun i hi=>⟨d i,(dn i hi).1,(cr i hi).symm,pa i hi,sb i hi⟩⟩
 refine ⟨b.rn,b.tn,b.un,n.gn,b.ur,n.gt,b.rt,b.rc,b.clear,b.res,
  res50 n,⟨_,n.c⟩,?_,cop,?_,?_,?_,?_,?_,?_⟩
 ·intro i hi
  obtain ⟨_,_,p,q,w,h⟩:=b.base i (sub hi)
  have div:B i∣S i:=⟨d i,(sb i hi).trans (mul_comm _ _)⟩
  exact ⟨(dn i hi).2,by have:=dd i hi;omega,p.of_isCoprime_of_dvd_left div,
   q.of_isCoprime_of_dvd_left div,w.of_isCoprime_of_dvd_left div,h.of_isCoprime_of_dvd_left div⟩
 ·intro i hi
  by_cases z:A i=0
  ·simp[z]
  have h:=b.deg i (sub hi)
  rw[pa i hi,natDegree_mul (dn i hi).1 z] at h
  have:=dd i hi
  omega
 ·intro i hi
  obtain ⟨g,pn,_⟩:=b.graph i (sub hi)
  rw[pa i hi,sb i hi,mul_assoc,scale_lift47] at g
  rw[hn i hi] at pn
  exact ⟨(mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (dn i hi).1),right_ne_zero_of_mul pn⟩
 ·intro i hi
  obtain ⟨_,_,M,e,mc⟩:=b.graph i (sub hi)
  exact take47 (dn i hi).1 (cr i hi)
   ((cr i hi).pow_right.of_isCoprime_of_dvd_right b.ur) ((hn i hi).symm.trans e) mc
 ·intro i hi
  have cp:IsCoprime (d i) t:=(b.base i (sub hi)).2.2.2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  exact take47 (dn i hi).1 cp (cp.of_isCoprime_of_dvd_right n.gt)
   ((hn i hi).symm.trans (n.hform (P i) (S i))) (tm i hi).symm
 ·intro i hi
  have h:=(b.base i (sub hi)).2.2.1.of_isCoprime_of_dvd_left (dl i hi)
  apply (b.many i (sub hi)).trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card
  intro k hk
  obtain ⟨mem,w,e⟩:=Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨mem,w,?_⟩
  rw[pa i hi,sb i hi,mul_assoc,eval_mul,eval_mul] at e
  apply mul_left_cancel₀ (grid_unit47 h k)
  rw[e]
  ring
 ·intro i hi j hj ne
  obtain ⟨nz,v⟩:=b.pair i (sub hi) j (sub hj) ne
  have eq:P i*S j+P j*S i=d i*d j*(A i*B j+A j*B i):=by
   rw[pa i hi,sb i hi,pa j hj,sb j hj]
   ring
  rw[eq] at nz v
  exact ⟨right_ne_zero_of_mul nz,((cr i hi).mul_left (cr j hj)).symm.dvd_of_dvd_mul_left v⟩
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 420000
section
set_option maxRecDepth 11000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
structure Ready44 (s:KerD45Syzygy D) (r t u:K[X]) (ix cut ℓ:ℕ):Prop where
 capMass:ℓ≤D.n0
 du:u.natDegree≤ r.natDegree
 funds:Funds44 (cost D) r.natDegree t.natDegree ix
 reserve:4374294345+38900*D.n3+4850*(off s).card+419875*ix+285442*r.natDegree+54248*u.natDegree+
     466925*t.natDegree+63848*(EuclideanDomain.gcd t (D.gj 0)).natDegree+212100*ℓ+216596*Tloss47 D t <
     19027*cost D+17054*D.n1+401784*cut+15758*D.n0
 limit:21*(ℓ+Tloss47 D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4≤94000
 time:21*(ℓ+Tloss47 D t)+8*(u.natDegree+t.natDegree)+2*t.natDegree+4+cost D+
     4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+u.natDegree+t.natDegree ≤428000 ∧
    7203900+4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+u.natDegree+t.natDegree≤7149380+cost D
def loss44 (D:KerD45Data) (ℓ:ℕ) (t:K[X]):=1521+ℓ+Tloss47 D t
def debt44 (D:KerD45Data) (ℓ:ℕ) (t u g:K[X]):=
  21*(ℓ+Tloss47 D t)+8*(u.natDegree+g.natDegree)+2*t.natDegree+4
def chosenE (D:KerD45Data):=cost D-218500
def drag52 (D:KerD45Data) (r t u g:K[X]):=
  4*D.n0+2*D.n1+2*Tloss47 D t+4*r.natDegree+u.natDegree+g.natDegree
def floor44 (D:KerD45Data) (r t u g:K[X]):=
  7367880+chosenE D-drag52 D r t u g
def amount44 (D:KerD45Data) (ℓ:ℕ) (t u g:K[X]) (cut width:ℕ):=
  64853200+8*chosenE D+6*cut-(debt44 D ℓ t u g+width)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix δ cut ℓ:ℕ} {s:KerD45Syzygy D}
variable (a:Graph47 D U P S r t u g ix (loss44 D ℓ t)) (ok:Ready44 s r t u ix cut ℓ)
variable {F:Bool→ Patch51} {R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L} {T J:K→ℕ} {y:K→ FractionRing K[X]} {h' f':BiPoly L}
variable (q:Base44 D U P S r t u g (loss44 D ℓ t) F dL y T)
variable (p:Top44 D U P S t ix δ h' f' R dL y J)
include a ok in
theorem debt_ok44 {width:ℕ} (hw:width≤2500):
  chosenE D+3*1477540=4*1048575+cost D+19820 ∧
  amount44 D ℓ t u g cut width+(debt44 D ℓ t u g+width)=64853200+8*chosenE D+6*cut ∧
  debt44 D ℓ t u g+width≤96500∧7203900≤ floor44 D r t u g:=by
  have gd:=natDegree_le_of_dvd a.gt a.tn
  have lim:=ok.limit
  have lo:=ok.funds.tlo
  have tm:=ok.time
  unfold floor44 drag52 amount44 chosenE debt44
  omega
include a ok in
theorem tax44 {Z₀ width:ℕ} (tr:7367880+chosenE D≤ Z₀+drag52 D r t u g)
  (hw:width≤2500) (band:width≤800∨7367880+chosenE D+8000≤Z₀+drag52 D r t u g)
  (de:δ≤4*ix+2)
  (f:13*(F false).cost+12*(F true).cost+25*(495*D.n0+431*D.n1)+
      25*64*(20*r.natDegree+9*u.natDegree+19*t.natDegree+6*g.natDegree) ≤
    25*(1755*2097152+778*D.n3+97*(off s).card+64*D.ResY.natDegree))
  (l:13*(R false).cost+12*(R true).cost+25*64*(D.ResY.natDegree+16*ix+4) ≤
    25*64*((20*1048575+9*cost D-4)+9*δ)):
  Funds44.scheme52 (cost D) r.natDegree t.natDegree ix δ (amount44 D ℓ t u g cut width) Z₀ (chosenE D) cut
   ((F false).cost+(R false).cost) ((F true).cost+(R true).cost):=by
  apply Funds44.scheme52_intro
  have gd:=natDegree_le_of_dvd (EuclideanDomain.dvd_gcd a.gt a.gc)
   (ne_zero_of_dvd_ne_zero a.tn (EuclideanDomain.gcd_dvd_left t (D.gj 0)))
  have fee:=ok.reserve
  obtain ⟨ec,eq,_,_⟩:=debt_ok44 a ok hw
  have pay:10100*width+2248*(7367880+chosenE D)≤10100*800+2248*(Z₀+drag52 D r t u g):=by
    clear * - tr hw band
    omega
  unfold drag52 at pay
  unfold debt44 at eq
  clear * - pay gd de f l fee ec eq
  have o:4≤20*1048575+9*cost D:=by omega
  zify [o] at pay gd de f l fee ec eq ⊢
  linarith only[pay,gd,de,f,l,fee,ec,eq]
end Crop51
end
end
section
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
open B6407NativePlace Darboux51 FifthJet Darboux51.Sections51
open Twin.Cool.Link.Root
namespace Crop51
local notation "EL" => FractionRing L[X]
local notation "V("y")" => eval₂RingHom ψ y
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
local notation "EK" => FractionRing K[X]
local notation "E("y")" => eval₂RingHom φ y
open Darboux51.Sections51.Mirror51
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix δ cut ℓ:ℕ} {s:KerD45Syzygy D}
variable (a:Graph47 D U P S r t u g ix (loss44 D ℓ t)) (ok:Ready44 s r t u ix cut ℓ)
variable {F:Bool→ Patch51} {R:Bool→ _root_.ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove.Rack L} {T J:K→ℕ} {y:K→ FractionRing K[X]} {h' f':BiPoly L}
variable (q:Base44 D U P S r t u g (loss44 D ℓ t) F dL y T)
variable (p:Top44 D U P S t ix δ h' f' R dL y J)
section
include a ok q p in
theorem band44 (de:δ≤4*ix+2) {j:K} (hj:j∈U):
  floor44 D r t u g≤ T j+J j∧T j+J j≤9200000:=by
  obtain ⟨A,R₀,_,h₀,k₀,e₀,_⟩:=q j hj
  obtain ⟨R₁,h₁,e₁,k₁,_⟩:=p j hj
  have lo:=ok.funds.tlo
  have hi:=ok.funds.thi
  have il:=ok.funds.ilo
  have b:=(a.base j hj).2.1
  rw[natDegree_mul (a.base j hj).1 a.tn] at h₁
  unfold floor44 chosenE drag52
  unfold loss44 at e₀
  constructor
  ·have lm:=ok.capMass
   clear * - h₀ h₁ e₀ e₁ lo lm
   omega
  ·clear * - k₀ k₁ h₀ h₁ de hi il b
   omega
include a ok q p in
theorem window44 (de:δ≤4*ix+2) (many:59000000000≤ U.card):
  ∃ (V:Finset K) (Z₀ width:ℕ),V⊆U∧73000000≤ V.card ∧
   7367880+chosenE D≤ Z₀+drag52 D r t u g∧Z₀≤12000000 ∧
   width≤2500 ∧ (width≤800∨7367880+chosenE D+8000≤Z₀+drag52 D r t u g) ∧
   ∀j∈V,T j+J j≤ Z₀∧Z₀≤ T j+J j+width:=by
  let b:=floor44 D r t u g
  -- The first ten intervals are narrower. Beyond them the increase in Z₀
  -- pays for the wider intervals in tax44.
  let k (j:K):=if T j+J j<b+8000 then (T j+J j-b)/800 else 10+(T j+J j-b-8000)/2501
  have n:7203900≤ b:=(debt_ok44 a ok (le_refl 2500)).2.2.2
  have ex (j:K) (hj:j∈U):k j∈Finset.range 805:=by
   have ht:=band44 a ok q p de hj
   rw[Finset.mem_range]
   unfold k
   split<;>omega
  have bins:∃i∈Finset.range 805,73000000<(U.filter (fun j=>k j=i)).card:=by
   by_contra! h
   have c:=Finset.sum_le_sum h
   rw[←Finset.card_eq_sum_card_fiberwise (s:=U) (t:=Finset.range 805) (f:=k)
    (fun {j} hj=>ex j hj),Finset.sum_const,Finset.card_range,smul_eq_mul] at c
   omega
  obtain ⟨i,hi,c⟩:=bins
  have l:=Finset.mem_range.mp hi
  have low:b≤9200000:=by
   obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0< U.card by omega)
   exact le_trans (band44 a ok q p de hj).1 (band44 a ok q p de hj).2
  have floor:7367880+chosenE D≤b+drag52 D r t u g:=by unfold b floor44;omega
  by_cases first:i<10
  ·refine ⟨U.filter (fun j=>k j=i),b+800*i+799,800,Finset.filter_subset _ U,c.le,
      by omega,by omega,by decide,Or.inl le_rfl,?_⟩
   intro j hj
   obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
   have s:b≤ T j+J j:=(band44 a ok q p de hj).1
   unfold k at e
   split at e<;>omega
  refine ⟨U.filter (fun j=>k j=i),b+8000+2501*(i-10)+2500,2500,
    Finset.filter_subset _ U,c.le,by omega,by omega,le_rfl,Or.inr (by omega),?_⟩
  intro j hj
  obtain ⟨hj,e⟩:=Finset.mem_filter.mp hj
  have low:b≤ T j+J j:=(band44 a ok q p de hj).1
  unfold k at e
  split at e<;>omega
end
section
include a ok q p in
theorem credit44 (de:δ≤4*ix+2) {j:K} (hj:j∈U) (red:(S j).natDegree+cut≤r.natDegree)
  {Z₀ width:ℕ} (hw:width≤2500) (tr:T j+J j≤ Z₀∧Z₀≤ T j+J j+width)
  (plan:Bool):
  earns44 (F plan) (R plan) D.f1 D.f0 h' f' r (S j*t) t dL (y j)
   (1048575+ix) (r.natDegree+t.natDegree) t.natDegree
   (if plan then amount44 D ℓ t u g cut width+Z₀+8*cut-(7348060+2*chosenE D)
    else amount44 D ℓ t u g cut width) Z₀:=by
  obtain ⟨A,R₀,hm,h₀,k₀,e₀,p₀⟩:=q j hj
  obtain ⟨R₁,h₁,e₁,k₁,p₁⟩:=p j hj
  let c:=r.natDegree-(S j).natDegree
  have b:=(a.base j hj).2.1
  have e:(S j*t).natDegree+c=r.natDegree+t.natDegree:=by
   rw[natDegree_mul (a.base j hj).1 a.tn]
   unfold c
   omega
  refine ⟨c,_,T j,_,J j,e,dvd_mul_left _ _,p₀ plan,p₁ plan,?_,tr.1⟩
  have l:=debt_ok44 a ok hw
  have redc:cut≤c:=by unfold c;omega
  clear * - tr hm h₀ h₁ e l redc de
  unfold loss44 at hm
  unfold debt44 at l
  have pos:7348060+2*chosenE D≤amount44 D ℓ t u g cut width+Z₀:=by clear * - l;omega
  cases plan<;>norm_num<;>omega
end
end Crop51
end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 420000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
section
include N NL in
theorem recoverGraph44 {ℓ:ℕ} (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B)
  (U:Finset K) (sub:U⊆u.V) (many:59000000000≤ U.card)
  (inj:Set.InjOn u.tag47 ↑U)
  (A E':K→ K[X]) (divs:∀y∈U,u.cancel44 y (A y) (E' y*v.t))
  (M G:K[X])
  (ct:ChartNative47 (x.d u.z u.hz.mem).D)
  (s:KerD45Syzygy (x.d u.z u.hz.mem).D)
  (k:∀i,(x.d u.z u.hz.mem).D.k i≤3)
  (a:Graph47 (x.d u.z u.hz.mem).D U A E' (p.r u.z) v.t M G
    (Roof47.excess v u.z) (loss44 (x.d u.z u.hz.mem).D ℓ v.t))
  (clean:∀y∈U,IsCoprime (E' y) (x.d u.z u.hz.mem).D.ResY)
  (cut:ℕ) (red:∀y∈U,(E' y).natDegree+cut≤(p.r u.z).natDegree)
  (ok:Ready44 s (p.r u.z) v.t M (Roof47.excess v u.z) cut ℓ):
  let D:=(x.d u.z u.hz.mem).D
  ∃ V:Finset RatK,V⊆U.image u.tag47∧73000000≤ V.card ∧
   ∃A g:BiPoly K,Recovered d D.f1 D.f0 A g 1300 V∧g.natDegree≤8∧A.natDegree≤31:=by
  intro D
  have eq (y:K) (hy:y∈U):φ (A y)=φ (E' y*v.t)*u.tag47 y:=
   (u.cancel_eq44 (sub hy) (divs y hy)).1
  have dy (y:K) (hy:y∈U):E(u.tag47 y) D.f0=E(u.tag47 y) D.f1*d.d1 (u.tag47 y):=
   u.tagD51 N x (sub hy)
  have ne:U.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by decide) many)
  obtain ⟨F,T,c₀,f⟩:=finite44 NL N a ct s k clean u.tag47 eq dy
  obtain ⟨δ,h',f',R,J,de,c₁,view,top⟩:=sky44 NL N a ct ne u.tag47 eq dy
  obtain ⟨W,Z₀,width,sw,nw,tr,zmax,hw,band,pay⟩:=window44 a ok f top de many
  have m:(W.image u.tag47).card=W.card:=Finset.card_image_of_injOn (inj.mono (show (↑W:Set K)⊆↑U from sw))
  have b:=ok.funds.blo
  obtain ⟨e₀,e₁,dl,_⟩:=debt_ok44 a ok hw
  have tax:=tax44 a ok tr hw band de c₀ c₁
  have time:7348060+2*chosenE D+(debt44 D ℓ v.t M G+width)≤Z₀+191000:=by
   have gd:=natDegree_le_of_dvd a.gt a.tn
   have tm:=ok.time
   dsimp only[D]
   clear * - tm tr e₀ gd hw band
   unfold debt44
   unfold drag52 at tr band
   omega
  have d₀:=fun (y:K) (hy:y∈W)=>credit44 a ok f top de (sw hy) (red y (sw hy)) hw (pay y hy)
  obtain ⟨V,sv,nv,result⟩:=u.tagPlans44 N NL (cut:=cut) x ch W (sw.trans sub)
   (lt_of_lt_of_le (by decide) (nw.trans_eq m.symm)) A (fun j=>E' j*v.t) (fun y hy=>divs y (sw hy))
   (fun y hy=>by
    have small:=red y (sw hy)
    have prod:=natDegree_mul_le (p:=E' y) (q:=v.t)
    omega)
   δ de h' f' view (b.trans (le_trans (show 7100≤1048575 by decide) (Nat.le_add_right _ _))) (F false) (F true) (R false) (R true)
   (chosenE D) (amount44 D ℓ v.t M G cut width) Z₀ (debt44 D ℓ v.t M G+width)
   ok.funds e₀ ((Nat.le_add_right _ (6*cut)).trans_eq e₁.symm) dl time zmax tax
   (fun y hy=>by simpa only [Bool.false_eq_true,ite_false] using d₀ y hy false)
   (fun y hy=>by simpa only [ite_true] using d₀ y hy true)
  have sz:73000000≤ V.card:=(nw.trans_eq m.symm).trans nv
  exact ⟨V,sv.trans (Finset.image_mono _ sw),sz,result⟩
end
section
end
end LinearJet.Pencil.Reduced.Equiv
section
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
section
def point (i:I):L:=ι (BinaryIRSProfile.domain i)
def countSet (D:KerD45Data) (A B:L[X]):=
  Finset.univ.filter (fun i:I=>A.eval (point i)=ι (D.y i)*B.eval (point i))
def hasHits (D:KerD45Data) (T:K[X]) (A B:L[X]) (ℓ:ℕ:=D.n0):Prop:=
  1477540≤(countSet D A B \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T
theorem point_inj:Function.Injective point:=fun _ _ h=>
  BinaryIRSProfile.domain.injective ((ι).injective h)
theorem shrink {ℓ:ℕ} {p q A B c T:K[X]} (D:KerD45Data)
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
  (many:1477540≤(fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T):
  hasHits D T (A.map ι) (B.map ι) ℓ:=by
  have sub:fitsProjective47 D p (q*T) T⊆countSet D (A.map ι) (B.map ι):=by
   intro i hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hi
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   apply Finset.mem_filter.mpr
   refine ⟨m,?_⟩
   rw[point,eval_map_apply,eval_map_apply,←map_mul]
   exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
  unfold hasHits
  refine le_trans many (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card ?_) _) _)
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
end
section
include N NL in
theorem promote {h f A g:BiPoly K} {y:RatK} {p q:K[X]}
  (qn:q≠0) (eq:φ p=φ q*y)
  (dy:E(y) f=E(y) h*d.d1 y)
  (ok:E(y) g≠0∧E(y) A=(E(y) g)^2*(E(y) h)^3*d.d2 y):
  let r:=ψ (μ p)/ψ (μ q)
  r=liftRat K L y ∧
  V(r) (g.map μ)≠0 ∧
  V(r) (f.map μ)=V(r) (h.map μ)*dL.d1 r ∧
  V(r) (A.map μ)=(V(r) (g.map μ))^2*(V(r) (h.map μ))^3*dL.d2 r:=by
  intro r
  have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] RatK)).mpr qn
  have e:r=liftRat K L y:=by
   unfold r
   rw[←liftRat_map,←liftRat_map,←map_div₀,eq,mul_div_cancel_left₀ _ n]
  obtain ⟨e₁,e₂⟩:=liftRat_d12 N NL y
  rw[e,←liftRat_eval,←liftRat_eval,←liftRat_eval,←liftRat_eval,←e₁,←e₂,ok.2,dy]
  simp only[map_mul,map_pow]
  exact ⟨trivial,(_root_.map_ne_zero _).mpr ok.1,trivial,trivial⟩
end
end Field44
end
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
open Field44
section
theorem one44 {ℓ:ℕ} {U:Finset K} {M:K[X]}
  (pr:Projective47 D U u.numer p.r (p.r u.z) v.t M
     (Roof47.excess v u.z) (1521+D.n0+Tloss47 D v.t))
  (strong:∀y∈U,1477540≤(fitsProjective47 D (u.numer y) (p.r y*v.t) v.t \
      (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D v.t)
  (sub:U⊆u.V) {y:K} (hy:y∈U) (limit:ℕ)
  (cut:limit≤(EuclideanDomain.gcd (p.r y) (u.numer y)).natDegree):
  ∃A B:K[X],IsCoprime A B∧B≠0∧φ A=φ B*u.tag47 y ∧
    A.natDegree≤1048575+Roof47.excess v u.z+B.natDegree ∧
    B.natDegree+limit≤(p.r u.z).natDegree+v.t.natDegree ∧
    hasHits D v.t (A.map ι) (B.map ι) ℓ ∧
    ∃c:K[X],IsCoprime (p.r u.z) c∧u.numer y=c*A∧p.r y*v.t=c*B:=by
  obtain ⟨A,B,c,pa,qb,cp⟩:=Sphere47.factor47 (u.numer y) (u.denom y) (u.dn (sub hy))
  have n:=u.dn (sub hy)
  rw[qb] at n
  have r:=pr.base y hy
  have k:IsCoprime (p.r u.z) c:=
   (r.2.2.2.2.2.symm.mul_right pr.rt).of_isCoprime_of_dvd_right ⟨_,qb⟩
  obtain ⟨eq,bn,ad⟩:=u.cancel_eq44 (sub hy) ⟨c,left_ne_zero_of_mul n,k,pa,qb⟩
  refine ⟨A,B,cp,bn,eq,ad,?_,shrink D pa qb r.2.2.1 (strong y hy),c,k,pa,qb⟩
  have b:=u.height47 (sub hy)
  rw[qb,natDegree_mul (left_ne_zero_of_mul n) bn] at b
  let h:=EuclideanDomain.gcd (p.r y) (u.numer y)
  have ha:h∣c*A:=by rw[←pa];exact EuclideanDomain.gcd_dvd_right _ _
  have hb:h∣c*B:=by rw[←qb,denom];exact dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _
  have hc:h∣c:=by
   obtain ⟨a,b,eq⟩:=cp
   have k:=dvd_add (dvd_mul_of_dvd_right ha a) (dvd_mul_of_dvd_right hb b)
   rwa [show a*(c*A)+b*(c*B)=c*(a*A+b*B) by ring,eq,mul_one] at k
  have lim:=cut.trans (natDegree_le_of_dvd hc (left_ne_zero_of_mul n))
  omega
end
end LinearJet.Pencil.Reduced.Equiv
section
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
def target (D:KerD45Data):L→ L:=Function.extend point (fun i=>ι (D.y i)) (fun _=>0)
theorem target_eq (D:KerD45Data) (i:I):target D (point i)=ι (D.y i):=point_inj.extend_apply _ _ _
def rateOf (k:ℕ):ℕ:=if k=0 then 0 else if k=1 then 4 else 10
