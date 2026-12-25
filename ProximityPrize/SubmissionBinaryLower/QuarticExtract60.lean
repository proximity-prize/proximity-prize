import ProximityPrize.SubmissionBinaryLower.QuarticRank60
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51
open Polynomial B6401ContactKerD FifthJet Jet51 Module Block
open scoped Classical
variable {K:Type} [Field K] [CharP K 2]
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
local notation "V("p")" => eval₂RingHom φ p
variable {d:Hasse (FractionRing K[X])} (N:Native (F:=K) d)
variable {h f A B g Γ R:BiPoly K}
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
include N in
theorem extractFive60 (p:Plane51 h f) (hn:h≠0)
  (root:∀a:K[X],a.derivative=0→∃z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5) (many:12000<s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y) (ny:∀y∈s,V(y) h≠0)
  (F:Five60 K M) (inj:F.faithful) (flat:F.flat h f)
  (q:∀u,∀y∈s,F.out y (value51 h f d y) u=0)
  (tc:∀u,(F.shift (S51 h f) u).cap 124)
  (pc:∀u,(F.top u).natDegree≤14)
  (kp:0< k)
  (d4:∀y∈s,paid k (F.four y))
  (topRows:∀w:Finset E,∃t⊆w,t.card≤13∧∀u,(∀y∈t,V(y) (F.top u)=0)→
   ∀y∈w,V(y) (F.top u)=0)
  (room:13*k<finrank K M):
  ∃ A g:BiPoly K,Recovered d h f A g 1300 s:=by
 refine quarticRank60 N p hn root hm fm many dy (F.shift (S51 h f))
   (fun u=>F.ok u (q u)) (F.shiftInj _ inj) tc pc topRows ?_
 intro r rs sz
 have h1 (y:E) (hy:y∈r):∃v:Packet K M k,∀u,v.pull u=0→F.four y u=0:=
   packetSingle N kp y (dy y (rs hy)) (ny y (rs hy)) F.mid flat (d4 y (rs hy))
 choose a ha using h1
 obtain ⟨u,nn,f₁⟩:=oneRankWitness r a
   (lt_of_le_of_lt (Nat.mul_le_mul_right k sz) room)
 exact ⟨u,nn,fun y hy=>ha y hy u (f₁ y hy)⟩
