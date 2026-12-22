import ProximityPrize.SubmissionBinaryLower.QuarticRank60
set_option Elab.async false
set_option maxHeartbeats 3200000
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
  (hm:h.natDegree≤5) (fm:f.natDegree≤5) (many:10648<s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y) (ny:∀y∈s,V(y) h≠0)
  (F:Five60 K M) (inj:F.faithful) (flat:F.flat h f)
  (q:∀u,∀y∈s,F.out y (value51 h f d y) u=0)
  (tc:∀u,(F.shift (S51 h f) u).cap 124)
  (pc:∀u,(F.top u).natDegree≤66)
  (kp:0< k) (jp:0< j)
  (d1:∀y∈s,paid k (F.one y (value51 h f d y)))
  (d2:∀y∈s,paid j (F.two y (value51 h f d y)))
  (rows:∃t⊆s,t.card≤190∧∀u,(∀y∈t,F.one y (value51 h f d y) u=0)→
   ∀y∈s,F.one y (value51 h f d y) u=0)
  (topRows:∀w:Finset E,∃t⊆w,t.card≤65∧∀u,(∀y∈t,V(y) (F.top u)=0)→
   ∀y∈w,V(y) (F.top u)=0)
  (room:190*k+65*j<finrank K M):
  ∃ A g:BiPoly K,Recovered d h f A g 1300 s:=by
 refine quarticRank60 N p hn root hm fm many dy (F.shift (S51 h f))
   (fun u=>F.ok u (q u)) (F.shiftInj _ inj) tc pc topRows ?_
 intro r rs sz
 obtain ⟨t,ts,tl,cover⟩:=rows
 have dj (y:E) (hy:y∈s):d.d1 (value51 h f d y)=0:=by
  have d₀:=evFirst N p y (dy y hy)
  have z:d.d2 0=0:=by rw[map_zero]
  rw[evSecond N p y (dy y hy),map_add,d.m1,d.m1,d.sq1,d.sq1,(iter N _).2.2,
    d₀,z,zero_mul,mul_zero,zero_mul,mul_zero,zero_add,zero_add]
 have h1 (y:E) (hy:y∈t):∃v:Packet K M k,∀u,v.pull u=0→F.one y (value51 h f d y) u=0:=
   packetPair N kp y (value51 h f d y^2) (dy y (ts hy)) (ny y (ts hy)) (d.sq1 _)
    F.c F.a (fun u=>(flat u).2.2) (fun u=>(flat u).1) (d1 y (ts hy))
 have h2 (y:E) (hy:y∈r):∃v:Packet K M j,∀u,v.pull u=0→F.two y (value51 h f d y) u=0:=
   packetPair N jp y (value51 h f d y) (dy y (rs hy)) (ny y (rs hy)) (dj y (rs hy))
    F.b F.a (fun u=>(flat u).2.1) (fun u=>(flat u).1) (d2 y (rs hy))
 choose a ha using h1
 choose b hb using h2
 obtain ⟨u,nn,f₁,f₂⟩:=twoRankWitness t r a b
   (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right k tl) (Nat.mul_le_mul_right j sz)) room)
 refine ⟨u,nn,?_,?_⟩
 ·intro y hy
  rw[F.dOne]
  exact cover u (fun z hz=>ha z hz u (f₁ z hz)) y hy
 intro y hy
 have e:=hb y hy u (f₂ y hy)
 simp only[Block.d₂,Five60.shift,map_add,map_mul]
 unfold Five60.two value51 at e
 convert e using 1
 ring
