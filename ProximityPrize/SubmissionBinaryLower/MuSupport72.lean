import ProximityPrize.SubmissionBinaryLower.AbPencil60

set_option linter.all false

section UnitMuSupport72
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section

open B6407NativeLabelAssembly
/-- The extra affine payment is needed only if a large normalized
    determinant and an unpaid four-row estimate occur together. -/
def MuRoom72 (t l v z:ℤ):Prop:=
 ∀ e c h:ℤ,0≤c → c+z≤t →
   2097156+8*v≤6*(t+l)+4*l+2*e+300+c+2*h →
   e+2097166+8*v≤7*(t+l)+l →
   12*(t+l)+4*l+4*e+8*c≤4194310+28*v+12*h

def MuSafe72 (D:KerD45Data):Prop:=
 MuRoom72 (cost D) (D.n0+D.n1:ℕ) D.n3 (denominator (D.gj 2)).natDegree

def MuFamily72:Prop:=
 ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I→ℕ,∀z∈S,∃D:KerD45Data,∃σ:KerD45Syzygy D,
   AbInput47 σ ∧ D.W_F=wt ∧ D.k=orders ∧ f.a z=D.gj 2 ∧ f.H*f.b z=D.gj 1 ∧ f.c z=D.gj 0 ∧
   r.M1 z=Mi D 1 ∧ f.H=loc (nativeHighSites D) ∧ MuSafe72 D

namespace Span47.Square
variable {f} {s:f.Span47} {r:f.Rich} (g:s.Square) (p:Parts (s:=s) r)
theorem muRows72 (wide:f.Wide) (h:f.MuFamily72):
  ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I→ℕ,∀ t:Parts (s:=s) r,∀z∈S,∃ y:AbRow g t z,cost y.D+r.l.natDegree=wt∧y.D.k=orders∧MuSafe72 y.D:=by
 obtain ⟨u,wt,orders,h⟩:=h
 refine ⟨u,wt+1-5242875+u.l.natDegree,orders,?_⟩
 intro t z hz
 obtain ⟨D,σ,⟨w,flat,nop,_,_,_,tail⟩,eqwt,ok,a,b,c,h1,hh,paid⟩:=h z hz
 obtain ⟨e⟩:=w.cool flat
 have hq: ¬Twin.FourthRows72 D:=by
  rintro (o|o) <;> apply nop <;> unfold CrossObjective6430
  ·iterate 10 right
   right;left;exact o
  iterate 7 right
  left
  omega
 have ho:=hh.trans (split_native47 σ)
 have lh:u.l=loc (low D):=by
  apply mul_left_cancel₀ f.hn
  rw[u.hl,loc_split σ,ho]
  ring
 refine ⟨⟨hz,wide,D,σ,w,e,hq,nop,tail,a,b,c,lh,ho,h1⟩,?_,ok,paid⟩
 change D.W_F+1-5242875+u.l.natDegree=_
 rw[eqwt]

variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i:K →+* F)
class MuBatch72 {g:s.Square} {p:Parts (s:=s) r} {i:K →+* F} (b:Batch g p i):Prop where
 safe:∀z,∀hz:z∈b.W,MuSafe72 (b.row z hz).D
include g p in
theorem muBatch72 (U:Finset K) (sub:U⊆S) (hs:9000000000≤ U.card)
  (det:g.DetCovered U) (nf:¬(f.restrict sub).Dependent)
  (pa:Param47 S 84 f.a) (pb:Param47 S 84 (fun z=>f.H*f.b z))
  (data:∀z∈S,AbRow g p z) (κ:ℕ)
  (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ)
  (ord:∀z,∀h:z∈S,∀w,∀hw:w∈S,(data z h).D.k=(data w hw).D.k)
  (paid:∀z,∀h:z∈S,MuSafe72 (data z h).D):∃ b:Batch g p i,MuBatch72 b:=by
 obtain ⟨y,sy⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have hy:=sub sy
 let T:=Ndom*g.t*p.FF y
 have tn:T≠0:=mul_ne_zero (mul_ne_zero ndomN g.tn) (p.fn g _ hy)
 have td:T.natDegree≤5000000:=by
  have d:=natDegree_mul_le (p:=Ndom) (q:=g.t)
  rw[locator_degree] at d
  have q:=p.fdz g (data y hy)
  have t:=g.td
  exact natDegree_mul_le.trans (by omega)
 have bn (z:K) (h:z∈S):=(data z h).b_ne
 have qn (z:K) (h:z∈S):(f.a z*(f.H*f.b z)).derivative≠0:=by
  rw[←(data z h).qeq];exact pow_ne_zero _ (data z h).qn
 obtain ⟨U₀,s₀,c₀,e₀⟩:=selectOrders47 pa pb bn qn sub hs i T td
 obtain ⟨U₁,s₁,c₁,e₁⟩:=pb.degree68 (s₀.trans sub) (Finset.card_pos.mp (by omega))
   (fun z hz=>mul_ne_zero f.hn (bn z (sub (s₀ hz))))
 obtain ⟨W,s₂,c₂,e₂⟩:=(pa.mul pb).deriv.degree68 (s₁.trans (s₀.trans sub))
   (Finset.card_pos.mp (by omega)) (fun z hz=>qn z (sub (s₀ (s₁ hz))))
 have sw:=s₂.trans (s₁.trans s₀)
 have e:=fun z (hz:z∈W) w (hw:w∈W)=>e₀ z (s₁ (s₂ hz)) w (s₁ (s₂ hw))
 have ws:=sw.trans sub
 obtain ⟨B,n,d,v⟩:=finite_common47 i W ws (by omega) pb bn T tn
  (fun z hz w hw x xx => (e z hz w hw x xx).2.1)
 let P:=loc (Twin.triple49 (data y hy).D)
 have sameP (z:K) (hz:z∈S):loc (Twin.triple49 (data z hz).D)=P:=by
  unfold P Twin.triple49
  rw[ord z hz y hy]
 have dd (M:Matrix (Fin 4) (Fin 4) K[X]) (h:∀i,∃z∈U,M i=f.row z):g.t^2*(B*P^2)∣M.det:=by
  refine det M h B P (fun z hz=>d z (sub hz)) ?_
  intro z hz
  rw[←sameP z (sub hz)]
  exact (data z (sub hz)).triple_dvd60
 have pn:P≠0:=loc_nonzero _
 have bp:=mul_ne_zero n (pow_ne_zero 2 pn)
 obtain ⟨cap,bc,vd,ud⟩:=g.trimCaps47 p data κ st U sub hs det nf _ bp dd
 obtain ⟨k⟩:=root4
 refine ⟨⟨W,by omega,fun z hz=>data z (ws hz),k,y,hy,T,rfl,?_,?_,B*P^2,bp,?_,κ,fun z hz w hw=>ord z (ws hz) w (ws hw),fun z hz=>st z (ws hz),cap,bc,vd,ud,?_,?_,?_⟩,⟨fun z hz=>paid z (ws hz)⟩⟩
 ·exact fun z hz w hw x xx => (e z hz w hw x xx).1
 ·exact fun z hz w hw x xx => (e z hz w hw x xx).2
 ·intro z hz x ht
  rw[vmul i x n (pow_ne_zero _ pn)]
  exact (v z hz x ht).trans (le_add_of_nonneg_right (vnn ..))
 ·intro z hz x ht
  rw[sameP,vmul i x n (pow_ne_zero _ pn),vpow i x pn]
  have:=v z hz x ht;omega
 ·intro M h
  apply dd
  intro j
  obtain ⟨z,hz,m⟩:=h j
  exact ⟨z,sw hz,m⟩
 ·intro z hz w hw
  have d:(f.H*f.b z).natDegree=(f.H*f.b w).natDegree:=e₁ z (s₂ hz) w (s₂ hw)
  rw[natDegree_mul f.hn (bn _ (ws hz)),natDegree_mul f.hn (bn _ (ws hw))] at d
  exact ⟨Nat.add_left_cancel d,e₂ z hz w hw⟩

end Span47.Square
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitMuSupport72
