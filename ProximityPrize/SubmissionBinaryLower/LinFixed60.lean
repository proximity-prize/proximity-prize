import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbCoeffs47
set_option Elab.async false

set_option linter.all false
section UnitLinFixed60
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
set_option maxHeartbeats 850000
namespace Family47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
theorem normLinear (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear):
  ∃ U⊆S,S.card≤ U.card+30000000∧∃ A B0 B1 C0 C1 C2 C3:K[X],
   A≠0∧A.natDegree≤364176∧B0.natDegree≤364176∧B1.natDegree≤364176 ∧
   C0.natDegree≤4558476∧C1.natDegree≤4558476∧C2.natDegree≤4558476∧C3.natDegree≤4558476 ∧
   ∀ z∈U,(∃ h:K[X],f.a z=h*A∧f.b z=h*(B0+zc47 q z*B1) ∧
    f.c z=h*cubic47 (zc47 q z) C0 C1 C2 C3) ∧
    f.H^3∣cubic47 (zc47 q z) C0 C1 C2 C3+A*(f.Y0+C (z^q)*f.Y1)^4+
    f.H*(B0+zc47 q z*B1)*(f.Y0+C (z^q)*f.Y1)^2:=by
 obtain ⟨u,v,r,rn,h⟩:=lin
 have pair:Pair47 f True r 0 u v 0:=by
  refine ⟨?_,?_,fun _=> ⟨rfl,rfl⟩,fun n=> (n trivial).elim⟩
  ·intro z hz;simpa only [ax47,mul_zero,add_zero] using rn
  ·intro z hz;simpa only [ax47,bx47,mul_zero,add_zero,zc47] using h z hz
 obtain ⟨p⟩:=pair.pack hq hs
 obtain ⟨t,w⟩:=p.low trivial
 have sz:=p.card
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< p.I₀.card)
 refine ⟨p.I₀,p.sub,by omega,p.R,p.U,p.V,p.c₀,p.c₁,p.c₂,p.c₃,?_,p.rd,p.ud,p.vd,
  p.c0d,p.c1d,p.c2d,p.c3d,?_⟩
 ·simpa only [ax47,t,mul_zero,add_zero] using p.active i hi
 intro z hz
 simpa only [ax47,bx47,t,w,mul_zero,add_zero] using And.intro (p.factor z hz) (p.contact z)
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
structure LinearJet where
 A:K[X]
 B₀:K[X]
 B₁:K[X]
 C₀:K[X]
 C₁:K[X]
 P:K[X]
 h:K→K[X]
 an:A≠0
 ad:A.natDegree≤364176
 b0d:B₀.natDegree≤364176
 b1d:B₁.natDegree≤364176
 c0d:C₀.natDegree≤4558476
 c1d:C₁.natDegree≤4558476
 pd:P.natDegree≤2461324
 ea: ∀z∈S,f.a z=h z*A
 eb: ∀z∈S,f.b z=h z*(B₀+zc47 q z*B₁)
 ec: ∀z∈S,f.c z=h z*(C₀+zc47 q z*f.H*P+zc47 q z^2*C₁)
 j0:f.H^3∣C₀+A*f.Y0^4+f.H*B₀*f.Y0^2
 j1:f.H^3∣C₁+A*f.Y1^4+f.H*B₁*f.Y1^2
 j2:f.H^2∣P+(B₀*f.Y1^2+B₁*f.Y0^2)
theorem linearJet (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear):
  ∃ U:Finset K,∃sub:U⊆S,70000000≤ U.card∧S.card≤ U.card+30000000∧Nonempty (f.restrict sub).LinearJet:=by
 obtain ⟨U,sub,sz,A,B0,B1,C0,C1,C2,C3,an,ad,d0,d1,e0,e1,e2,e3,h⟩:=
  f.normLinear hq hs lin
 let D0:=C0+A*f.Y0^4+f.H*B0*f.Y0^2
 let D1:=C1+f.H*(B0*f.Y1^2+B1*f.Y0^2)
 let D2:=C2+A*f.Y1^4+f.H*B1*f.Y1^2
 have div (z:K) (hz:z∈U):f.H^3∣cubic47 (zc47 q z) D0 D1 D2 C3:=by
  convert (h z hz).2 using 1
  unfold cubic47 D0 D1 D2 zc47
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 obtain ⟨j0,j2,j1,h3⟩:=cubic47_dvd hq (by omega:4≤ U.card) div
 have z3:C3=0:=by
  by_contra n
  have:=natDegree_le_of_dvd h3 n
  rw[natDegree_pow] at this
  have:=f.hd
  omega
 have hp:f.H∣C1:=by
  have v:=(dvd_pow_self f.H (by decide:3≠0)).trans j2
  have dv:=dvd_sub v (dvd_mul_right f.H (B0*f.Y1^2+B1*f.Y0^2))
  rw[show D1-f.H*(B0*f.Y1^2+B1*f.Y0^2)=C1 by unfold D1;ring] at dv
  exact dv
 obtain ⟨P,ep⟩:=hp
 have pd:P.natDegree≤2461324:=by
  by_cases pn:P=0
  ·simp[pn]
  have cubicCap69 (z:K) (hz:z∈U):
    (cubic47 (zc47 q z) C0 C1 C2 C3).natDegree≤2461324+f.H.natDegree:=by
   obtain ⟨g,ga,_,gc⟩:=(h z hz).1
   have gn:g≠0:=by
    intro hn
    exact f.an z (sub hz) (by rw[ga,hn,zero_mul])
   by_cases cz:cubic47 (zc47 q z) C0 C1 C2 C3=0
   ·rw[cz,natDegree_zero];omega
   have cap:=f.cf z (sub hz)
   rw[gc,natDegree_mul gn cz] at cap
   omega
  have bound:=(cubic47_deg hq (by omega:4≤U.card) cubicCap69).2.1
  rw[ep,natDegree_mul f.hn pn] at bound
  omega
 have jP:f.H^2∣P+(B0*f.Y1^2+B1*f.Y0^2):=by
  unfold D1 at j2
  rw[ep,←mul_add,pow_succ' f.H 2,mul_dvd_mul_iff_left f.hn] at j2
  exact j2
 choose! g ga gb gc using fun z hz=> (h z hz).1
 refine ⟨U,sub,by omega,sz,A,B0,B1,C0,C2,P,g,an,ad,d0,d1,e0,e2,pd,ga,gb,?_,j0,j1,jP⟩
 intro z hz
 change f.c z=g z*(C0+zc47 q z*f.H*P+zc47 q z^2*C2)
 rw[gc z hz,cubic47,z3,ep]
 ring
end Family47
namespace AbForce48
def peaks (D:KerD45Data):=Finset.univ.filter fun i:I=>3≤ D.k i
theorem peaks_Q (S:KerD45Syzygy D):
  (loc (off S)*loc (highPlaneSites S))^4*(loc (off S))^4 *loc (peaks D)^8∣S.Q2.comp (X^2):=by
 let G:=highPlaneSites S
 let O:=off S
 let w (i:I):=(if i∈O then 8 else 0)+(if i∈G then 4 else 0)+(if 3≤ D.k i then 8 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc O*loc G)^4*(loc O)^4*loc (peaks D)^8:=by
  have ofil:Finset.univ.filter (fun i=> i∈O)=O:=by ext;simp
  have gfil:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[← Finset.prod_filter,← Finset.prod_filter,← Finset.prod_filter,ofil,gfil,Finset.prod_pow,Finset.prod_pow,Finset.prod_pow]
  unfold loc peaks;ring
 rw[←he]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹, ?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[← map_mul,inv_mul_cancel₀ hn,map_one]
 intro i _
 by_cases out:i∈O
 ·obtain ⟨hi,hn⟩:=(Finset.mem_filter.mp out).2
  have ng:i∉G:=fun h=> hn (Finset.mem_filter.mp h).1
  have no: ¬S.isU0 i:=fun h=> hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U1 i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,ng]
  split_ifs<;>omega
 by_cases inn:i∈G
 ·have hi:=(Finset.mem_filter.mp inn).2
  have d:=(pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U0 i)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,inn]
  split_ifs<;>omega
 have low:D.k i<2:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,fun hi=>inn (Finset.mem_filter.mpr ⟨hi,h⟩)⟩)
 simp[w,out,inn,show ¬3≤ D.k i by omega]
end AbForce48
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
def low51:ℕ:=2097152-f.H.natDegree
theorem short47 (z:K) (hz:z∈S) (N T:K[X]) (tn:T≠0)
  (nd:N.natDegree≤1412750) (td:T.natDegree≤364176)
  (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2]
  ring
 obtain ⟨m,me⟩:=f.fit z hz
 change f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2=f.H^3*m at me
 let W:=f.a z*N^4+f.H*f.b z*T^2*N^2+f.c z*T^4
 have dvd:f.H^3∣W:=by
  refine ⟨T^4*m+f.a z*f.H*J^2+f.b z*T^2*J,?_⟩
  unfold W
  rw[F,E]
  linear_combination T^4*me
 have n:W≠0:=f.noRoot z hz N T tn
 have top:=natDegree_le_of_dvd dvd n
 rw[natDegree_pow] at top
 have hd:=f.hd
 have hu:=f.hu
 have a:(f.a z*N^4).natDegree<3*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  have:=f.support _ hz
  omega
 have b:(f.H*f.b z*T^2*N^2).natDegree<3*f.H.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*f.b z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*f.b z) (q:=T^2)
  have e:=natDegree_mul_le.trans (Nat.add_le_add (le_refl f.H.natDegree) (f.bd _ hz))
  rw[natDegree_pow] at d h
  omega
 have c:(f.c z*T^4).natDegree<3*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  have:=f.cf _ hz
  omega
 have d:W.natDegree<3*f.H.natDegree:=
  lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
   (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt a b)) c)
 have:=f.hd
 omega
namespace LinearJet
variable {f} (j:f.LinearJet)
theorem flat_of_many (hs:1≤ S.card):(j.B₀*j.B₁).derivative=0:=by
 by_contra n
 obtain ⟨z,hz⟩:=Finset.card_pos.mp hs
 obtain ⟨T,te⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (j.B₀*j.B₁))
 let B:=j.B₀+zc47 q z*j.B₁
 obtain ⟨N,ne⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (B*j.P))
 have tn:T≠0:=by intro h;rw[h,zero_pow (by decide:2≠0)] at te;exact n te
 have td:T.natDegree≤364176:=by
  have m:=((natDegree_derivative_le (j.B₀*j.B₁)).trans (Nat.sub_le _ _)).trans
    (natDegree_mul_le.trans (Nat.add_le_add j.b0d j.b1d))
  rw[te,natDegree_pow] at m
  have:=f.hd
  omega
 have nd:N.natDegree≤1412750:=by
  have b:B.natDegree≤364176:=by
   exact (natDegree_add_le _ _).trans (max_le j.b0d
    (natDegree_mul_le.trans (by rw[zc47_deg,zero_add];exact j.b1d)))
  have m:=((natDegree_derivative_le (B*j.P)).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add b j.pd))
  rw[ne,natDegree_pow] at m
  omega
 apply f.short47 z hz N T tn nd td
 obtain ⟨v,e⟩:=j.j2
 have g:B*j.P+(j.B₀^2*f.Y1^2+zc47 q z*j.B₁^2*f.Y0^2+j.B₀*j.B₁*(f.msg z)^2)=
   f.H^2*(B*v):=by
  rw[msg,add_pow_char _ _ 2]
  unfold B zc47
  linear_combination (j.B₀+C (z^q)^2*j.B₁)*e
 have r:=congrArg derivative g
 rw[derivative_add,ne,derivative_add,derivative_add,derivative_mul,derivative_square,
   derivative_square,zero_mul,mul_zero,zero_add,derivative_mul,derivative_square,
   derivative_mul,zc47,derivative_square,derivative_square,zero_mul,mul_zero,zero_add,mul_zero,
   add_zero,zero_add,derivative_mul (f:=j.B₀*j.B₁),te,derivative_square,mul_zero,add_zero,
   zero_mul,zero_add,derivative_mul (f:=f.H^2),derivative_square,zero_mul,zero_add] at r
 exact ⟨_,r⟩
end LinearJet
end Family47
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
section
def x (q:ℕ) (z:K):K[X]:=C (z^q)
def B (z:K):=j.B₀+zc47 q z*j.B₁
def Pz (z:K):=j.C₀+zc47 q z*f.H*j.P+zc47 q z^2*j.C₁
theorem hn (z:K) (hz:z∈S):j.h z≠0:=by
 intro e
 apply f.an z hz
 rw[j.ea _ hz,e,zero_mul]
theorem local_eq (z:K):f.H^3∣j.A*(f.msg z)^4+f.H*j.B z*(f.msg z)^2+j.Pz z:=by
 let t:=zc47 q z
 have m:=mul_dvd_mul_left f.H j.j2
 rw[←pow_succ' f.H 2] at m
 have h:=dvd_add (dvd_add j.j0 (dvd_mul_of_dvd_right j.j1 (t^2)))
  (dvd_mul_of_dvd_right m t)
 convert h using 1
 unfold msg Pz B t zc47
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 ring
structure Pencil where
 g:K[X]
 r₀:K[X]
 r₁:K[X]
 gn:g≠0
 cop:IsCoprime r₀ r₁
 e0:j.B₀=g*r₀^2
 e1:j.B₁=g*r₁^2
 L:K[X]
 lp:g*j.P=L^2
 hit:f.H∣g*(r₁*f.Y0+r₀*f.Y1)+L
end
section
private theorem sq_pair {a b:K[X]} (cop:IsCoprime a b)
  (flat:(a*b).derivative=0): ∃ v:K[X],a=v^2:=by
 apply (derivative_eq_zero_iff_sq _).mp
 rw[derivative_mul] at flat
 have d:a∣a.derivative:=
  cop.dvd_of_dvd_mul_right (show a∣a.derivative*b by
   rw[(eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)]
   exact dvd_mul_right _ _)
 by_cases h:a.natDegree=0
 ·exact derivative_of_natDegree_zero h
 by_contra n
 exact (not_lt_of_ge (natDegree_le_of_dvd d n)) (natDegree_derivative_lt h)
theorem pencil (hard:f.Hard) (sz:1≤ S.card):Nonempty j.Pencil:=by
 have active:j.B₀≠0∨j.B₁≠0:=by
  obtain ⟨z,hz⟩:=Finset.card_pos.mp sz
  obtain ⟨_,_,_,h⟩:=hard
  by_contra! h0
  exact (h z hz).1 (by rw[j.eb _ hz,h0.1,h0.2,mul_zero,zero_add,mul_zero])
 obtain ⟨g,u,v,gn,cop,e,e'⟩:=Span47.split_pair active
 have flat:=j.flat_of_many sz
 rw[e,e',show g*u*(g*v)=g^2*(u*v) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add] at flat
 have uv:=(mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ gn)
 obtain ⟨r₀,e0⟩:=sq_pair cop uv
 obtain ⟨r₁,e1⟩:=sq_pair cop.symm (by rw[mul_comm];exact uv)
 rw[e0,e1] at cop
 rw[e0] at e
 rw[e1] at e'
 have cp:IsCoprime r₀ r₁:=IsCoprime.mono
   (dvd_pow_self _ (by decide:2≠0)) (dvd_pow_self _ (by decide:2≠0)) cop
 have gd:g.natDegree≤364176:=by
  rcases active with n|n
  ·exact (natDegree_le_of_dvd ⟨_,e⟩ n).trans j.b0d
  ·exact (natDegree_le_of_dvd ⟨_,e'⟩ n).trans j.b1d
 let W:=g*(r₁*f.Y0+r₀*f.Y1)
 obtain ⟨w,ew⟩:=j.j2
 have E:g*j.P+W^2=f.H^2*(g*w):=by
  unfold W
  rw[mul_pow,add_pow_char _ _ 2]
  rw[e,e'] at ew
  linear_combination g*ew
 have dz:(g*j.P).derivative=0:=by
  have d:=congrArg derivative E
  rw[derivative_add,derivative_square,add_zero,derivative_mul (f:=f.H^2),
    derivative_square,zero_mul,zero_add] at d
  by_contra n
  have lb:=natDegree_le_of_dvd (show f.H^2∣(g*j.P).derivative from ⟨_,d⟩) n
  rw[natDegree_pow] at lb
  have:=natDegree_derivative_le (g*j.P)
  have:=natDegree_mul_le.trans (Nat.add_le_add gd j.pd)
  have:=f.hd
  omega
 obtain ⟨L,hL⟩:=(derivative_eq_zero_iff_sq _).mp dz
 refine ⟨g,r₀,r₁,gn,cp,e,e',L,hL,?_⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[add_pow_char _ _ 2,add_comm,←hL]
 exact ⟨_,E⟩
end
section
theorem polar:j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=0:=by
 obtain ⟨u0,e0⟩:=j.j0
 obtain ⟨u1,e1⟩:=j.j1
 obtain ⟨u2,e2⟩:=j.j2
 have E:j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=
   f.H^3*(j.B₁^2*u0+j.B₀^2*u1+j.A*f.H*u2^2+j.B₀*j.B₁*u2):=by
  have d:=congrArg (fun x:K[X]=> x^2) e2
  change (j.P+_)^2=(f.H^2*u2)^2 at d
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2] at d
  linear_combination j.B₁^2*e0+j.B₀^2*e1+j.A*d+f.H*j.B₀*j.B₁*e2-
   (j.A*(j.B₁^2*f.Y0^4+j.B₀^2*f.Y1^4)+
    f.H*j.B₀*j.B₁*(j.B₁*f.Y0^2+j.B₀*f.Y1^2))*CharTwo.two_eq_zero (R:=K[X])
 let W:=j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P
 by_contra n
 have lb:=natDegree_le_of_dvd (show f.H^3∣W from ⟨_,E⟩) n
 rw[natDegree_pow] at lb
 have a:=(natDegree_mul_le (p:=j.B₁^2) (q:=j.C₀))
 have b:=(natDegree_mul_le (p:=j.B₀^2) (q:=j.C₁))
 have c:=(natDegree_mul_le (p:=j.A) (q:=j.P^2))
 rw[natDegree_pow] at a b c
 have h:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu j.b0d)) j.b1d)) j.pd)
 have:=j.ad
 have:=j.b0d
 have:=j.b1d
 have:=j.c0d
 have:=j.c1d
 have:=j.pd
 have:=f.hd
 have w:W.natDegree≤3*f.H.natDegree-1:=
  (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))) (by omega))
 omega
namespace Pencil
variable {j} (p:j.Pencil)
def r (z:K):=p.r₀+x q z*p.r₁
theorem r2 (z:K):j.B z=p.g*(p.r z)^2:=by
 rw[B,p.e0,p.e1,r,add_pow_char _ _ 2,zc47,x];ring
theorem br (z:K) (hz:z∈S):f.b z=j.h z*p.g*(p.r z)^2:=by
 rw[j.eb _ hz]
 change j.h z*j.B z=_
 rw[p.r2];ring
theorem cr (z:K):
  p.g^2*p.r₁^4*j.Pz z+p.g^2*(p.r z)^4*j.C₁+
   j.A*j.P^2+f.H*p.g^2*(p.r z)^2*p.r₁^2*j.P=0:=by
 have h:=j.polar
 rw[p.e0,p.e1] at h
 unfold Pz r x zc47
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 linear_combination h+(p.g^2*p.r₁^4*(C (z^q)^4*j.C₁+C (z^q)^2*f.H*j.P))*
   CharTwo.two_eq_zero (R:=K[X])
end Pencil
end
namespace Pencil
variable {j} (p:j.Pencil)
section
def discr (a b c:K[X]):=(a*c).derivative^2+(a*b).derivative*(b*c).derivative
theorem deal (A G g U V P Q C D:K[X])
  (gn:g≠0) (cp:IsCoprime U V) (gp:g*P=Q^2)
  (e:g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0):
  U^8∣discr A (G*g*U^2) C:=by
 have pm:g*(A*G*P).derivative=P*(A*G*g).derivative:=by
  have d:=congrArg derivative gp
  rw[derivative_square,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have ec:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))= (A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have dc:=congrArg derivative ec
 rw[derivative_square,derivative_mul,derivative_square,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),derivative_fourth,
  zero_mul,zero_add,derivative_mul (f:=U^4),derivative_fourth,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),derivative_square,derivative_square,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
 have cd:=(mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
 have ed:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[←gp]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have dd:=congrArg derivative ed
 simp only[derivative_add,derivative_mul,derivative_square,derivative_fourth,
   zero_mul,mul_zero,zero_add,add_zero] at dd
 have dd':g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
   P^2*(A*G*g).derivative=0:=by
  simpa only [derivative_mul] using dd
 have ee:V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative:=by
  linear_combination cd-(U^4*(A*D).derivative+
   U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
 apply (cp.pow_right).pow_left.dvd_of_dvd_mul_left (y:=V^8)
 refine ⟨discr A (G*g*V^2) D,?_⟩
 have norm (X₁ X₂:K[X]):
   discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
    X₁^4*(A*G*g).derivative*(G*g*X₂).derivative:=by
  unfold discr
  rw[show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
    show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
    derivative_mul (f:=A*G*g),derivative_square,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),derivative_square,mul_zero,add_zero]
  ring
 rw[norm,norm]
 have e2:=congrArg (fun t:K[X]=> t^2) ee
 change (_:K[X])^2=(_+_)^2 at e2
 rw[add_pow_char _ _ 2] at e2
 have p2:=congrArg (fun t:K[X]=> t^2) pm
 change (_:K[X])^2=_^2 at p2
 apply mul_left_cancel₀ (pow_ne_zero 2 gn)
 linear_combination g^2*e2+U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
end
section
def q0:=(j.A*f.H*p.g).derivative
theorem deal_z (z:K) (hz:z∈S):
  (j.h z*(p.r z)^2)^4∣discr (f.a z) (f.H*f.b z) (f.c z):=by
 have cop:IsCoprime (p.r z) p.r₁:=p.cop.add_mul_right_left _
 have d:=deal _ _ _ _ _ _ _ _ _ p.gn cop p.lp (p.cr z)
 have e:discr (f.a z) (f.H*f.b z) (f.c z) =
   (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
  have rule (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[rule,rule,rule]
  ring
 rw[e,mul_pow,←pow_mul]
 exact mul_dvd_mul_left _ d
theorem plane_z (z:K) (hz:z∈S) {D:KerD45Data} (s:KerD45Syzygy D)
  (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1):
  delta s∣j.h z*(p.r z)^2*p.q0*s.R:=by
 let m:=j.h z*s.R
 have ea:=syzygy_derivative s 2
 have eb:=syzygy_derivative s 1
 rw[←a,j.ea z hz,show j.h z*j.A*s.R=j.A*m by unfold m;ring] at ea
 rw[←b,p.br z hz,show f.H*(j.h z*p.g*(p.r z)^2)*s.R=
  (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
  derivative_mul,derivative_square,zero_mul,zero_add] at eb
 refine ⟨f.H*p.g*(p.r z)^2*((D.Pj 2).comp (X^2))+j.A*((D.Pj 1).comp (X^2)),?_⟩
 have id:j.h z*(p.r z)^2*p.q0*s.R=
   f.H*p.g*(p.r z)^2*(j.A*m).derivative+j.A*((p.r z)^2*(f.H*p.g*m).derivative):=by
  rw[q0,mul_assoc j.A f.H p.g,derivative_mul,
    derivative_mul (f:=j.A) (g:=m),derivative_mul (f:=f.H*p.g) (g:=m)]
  change _=_+_
  linear_combination -(j.A*f.H*p.g*(p.r z)^2*m.derivative)*CharTwo.two_eq_zero (R:=K[X])
 rw[id,ea,eb]
 unfold delta
 ring
theorem k_cover {K0 u Q B D R E:K[X]} (kn:K0≠0) (n:u≠0)
  (rel:(K0*u)^2∣D*B) (low:D∣K0*u*Q*R)
  (cu:IsCoprime u Q):
  u∣(D*E+R)*B:=by
 have a:u∣D*B:=(dvd_mul_left _ _).trans ((dvd_pow_self _ (by decide:2≠0)).trans rel)
 have b:u∣R*B:=by
  apply cu.dvd_of_dvd_mul_left
  have d:=rel.trans (mul_dvd_mul_right low B)
  rw[sq,mul_assoc (K0*u) Q R,mul_assoc (K0*u)] at d
  rw[mul_assoc Q] at d
  exact (dvd_mul_left _ _).trans ((mul_dvd_mul_iff_left (mul_ne_zero kn n)).mp d)
 rw[add_mul,mul_right_comm]
 exact dvd_add (dvd_mul_of_dvd_left a _) b
end
end Pencil
end LinearJet
end
end Family47
end
section
set_option maxHeartbeats 1950000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
local notation "L" => AlgebraicClosure K
local notation "ι" => algebraMap K L
theorem select60 (j:f.LinearJet) (pa:Span47.Param47 S 84 f.a) (T:K[X]) (tn:T≠0)
 (V:Finset K) (sub:V⊆S) (sz:84*T.natDegree<V.card):
 ∃W⊆V,V.card≤W.card+84*T.natDegree ∧
  ∃B:K[X],∃m:K→K[X],B≠0∧∀z∈W,j.h z=B*m z∧IsCoprime (m z) T:=by
 obtain ⟨W,wv,n,all⟩:=pa.select_v4roots ι sub (Finset.card_pos.mp (by omega))
  (fun z hz=>f.an z (sub hz)) T
 rw[mul_comm _ 84] at n
 have ws:=wv.trans sub
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<W.card by omega)
 have yn:=j.hn y (ws hy)
 let B:=EuclideanDomain.gcd (j.h y) (T^364176)
 have bn:B≠0:=ne_zero_of_dvd_ne_zero yn (EuclideanDomain.gcd_dvd_left _ _)
 have same (z:K) (hz:z∈W) (x:L) (a:0<v4 ι x T):v4 ι x (j.h z)=v4 ι x (j.h y):=by
  have r:=all z hz y hy x (Multiset.mem_toFinset.mpr ((mem_roots (mapN ι tn)).mpr ((vroot ι x tn).mp a)))
  have h:v4 ι x (f.a z)=v4 ι x (f.a y):=congrArg Nat.cast r
  rw[j.ea z (ws hz),j.ea y (ws hy),vmul _ _ (j.hn z (ws hz)) j.an,vmul _ _ yn j.an] at h
  exact add_right_cancel h
 have dv (z:K) (hz:z∈W):B∣j.h z:=by
  apply at4_dvd47 ι bn
  intro x _
  by_cases a:0<v4 ι x T
  ·rw[same z hz x a];exact vdvd ι x yn (EuclideanDomain.gcd_dvd_left _ _)
  have h:=vdvd ι x (pow_ne_zero 364176 tn) (show B∣T^364176 from EuclideanDomain.gcd_dvd_right _ _)
  rw[vpow ι x tn] at h
  have:=vnn ι x (j.h z)
  omega
 choose! m hm using fun z hz=>show ∃a,j.h z=B*a from dv z hz
 refine ⟨W,wv,n,B,m,bn,fun z hz=>⟨hm z hz,?_⟩⟩
 rw[Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
 simp only[aeval_def,eval₂_eq_eval_map]
 intro x
 by_cases a:(T.map ι).eval x=0
 ·have v:=(vroot ι x tn).mpr a
  have hd:=(natDegree_le_of_dvd (show j.h y∣f.a y from ⟨_,j.ea y (ws hy)⟩) (f.an y (ws hy))).trans (f.ad y (ws hy))
  have bd:=(Span47.Square.vmax47 ι x _ yn).trans (Int.ofNat_le.mpr hd)
  have g:At4 ι x B (v4 ι x (j.h y)):=by
   rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (j.h y) (T^364176)]
   exact (((a4 ι x _).mul (a40 ι x _)).weaken (by omega)).add
    ((((a4 ι x T).pow 364176).mul (a40 ι x _)).weaken (by omega))
  have h:=same z hz x v
  have nz:=j.hn z (ws hz)
  rw[hm z hz] at nz
  have mn:=right_ne_zero_of_mul nz
  rw[hm z hz,vmul ι x bn mn] at h
  left;intro e
  have:=g bn
  have:=(vroot ι x mn).mpr e
  omega
 exact Or.inr a
end Pencil
end LinearJet
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitLinFixed60
