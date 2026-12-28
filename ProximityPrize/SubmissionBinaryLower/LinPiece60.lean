import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbCoeffs47
set_option linter.all false
set_option Elab.async false
section
section UnitLinFixed60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 850000
namespace ubr
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem normLinear (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear):
  ∃ U⊆S,S.card≤ U.card+30000000∧∃ A B0 B1 C0 C1 C2 C3:K[X],
   A≠0∧A.natDegree≤366488∧B0.natDegree≤366488∧B1.natDegree≤366488 ∧
   C0.natDegree≤4560788∧C1.natDegree≤4560788∧C2.natDegree≤4560788∧C3.natDegree≤4560788 ∧
   ∀ z∈U,(∃ h:K[X],f.a z=h*A∧f.b z=h*(B0+zc47 q z*B1) ∧
    f.c z=h*ugz (zc47 q z) C0 C1 C2 C3) ∧
    f.H^3∣ugz (zc47 q z) C0 C1 C2 C3+A*(f.Y0+C (z^q)*f.Y1)^4+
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
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
structure LinearJet where
 A:K[X]
 B₀:K[X]
 B₁:K[X]
 C₀:K[X]
 C₁:K[X]
 P:K[X]
 h:K→K[X]
 an:A≠0
 ad:A.natDegree≤366488
 b0d:B₀.natDegree≤366488
 b1d:B₁.natDegree≤366488
 c0d:C₀.natDegree≤4560788
 c1d:C₁.natDegree≤4560788
 pd:P.natDegree≤2463636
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
 have div (z:K) (hz:z∈U):f.H^3∣ugz (zc47 q z) D0 D1 D2 C3:=by
  convert (h z hz).2 using 1
  unfold ugz D0 D1 D2 zc47
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 obtain ⟨j0,j2,j1,h3⟩:=u4A hq (by omega:4≤ U.card) div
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
 have pd:P.natDegree≤2463636:=by
  by_cases pn:P=0
  ·simp[pn]
  have cubicCap69 (z:K) (hz:z∈U):
    (ugz (zc47 q z) C0 C1 C2 C3).natDegree≤2463636+f.H.natDegree:=by
   obtain ⟨g,ga,_,gc⟩:=(h z hz).1
   have gn:g≠0:=by
    intro hn
    exact f.an z (sub hz) (by rw[ga,hn,zero_mul])
   by_cases cz:ugz (zc47 q z) C0 C1 C2 C3=0
   ·rw[cz,natDegree_zero];omega
   have cap:=f.cf z (sub hz)
   rw[gc,natDegree_mul gn cz] at cap
   omega
  have bound:=(uwj hq (by omega:4≤U.card) cubicCap69).2.1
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
 rw[gc z hz,ugz,z3,ep]
 ring
end ubr
namespace uhr
def peaks (D:ubN):=Finset.univ.filter fun i:I=>3≤ D.k i
theorem peaks_Q (S:ubh D):
  (loc (off S)*loc (ueL S))^4*(loc (off S))^4 *loc (peaks D)^8∣S.Q2.comp (X^2):=by
 let G:=ueL S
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
  have d:=(u03 _ _ _).mpr (S.uAWN i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,ng]
  split_ifs<;>omega
 by_cases inn:i∈G
 ·have hi:=(Finset.mem_filter.mp inn).2
  have d:=(u03 _ _ _).mpr (S.uAkR i)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,inn]
  split_ifs<;>omega
 have low:D.k i<2:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,fun hi=>inn (Finset.mem_filter.mpr ⟨hi,h⟩)⟩)
 simp[w,out,inn,show ¬3≤ D.k i by omega]
end uhr
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
def low51:ℕ:=2097152-f.H.natDegree
theorem uDLx (z:K) (hz:z∈S) (N T:K[X]) (tn:T≠0)
  (nd:N.natDegree≤1415062) (td:T.natDegree≤366488)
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
theorem uCEM (hs:1≤ S.card):(j.B₀*j.B₁).derivative=0:=by
 by_contra n
 obtain ⟨z,hz⟩:=Finset.card_pos.mp hs
 obtain ⟨T,te⟩:=(uiP _).mp (ukK (j.B₀*j.B₁))
 let B:=j.B₀+zc47 q z*j.B₁
 obtain ⟨N,ne⟩:=(uiP _).mp (ukK (B*j.P))
 have tn:T≠0:=by intro h;rw[h,zero_pow (by decide:2≠0)] at te;exact n te
 have td:T.natDegree≤366488:=by
  have m:=((natDegree_derivative_le (j.B₀*j.B₁)).trans (Nat.sub_le _ _)).trans
    (natDegree_mul_le.trans (Nat.add_le_add j.b0d j.b1d))
  rw[te,natDegree_pow] at m
  have:=f.hd
  omega
 have nd:N.natDegree≤1415062:=by
  have b:B.natDegree≤366488:=by
   exact (natDegree_add_le _ _).trans (max_le j.b0d
    (natDegree_mul_le.trans (by rw[upZ,zero_add];exact j.b1d)))
  have m:=((natDegree_derivative_le (B*j.P)).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add b j.pd))
  rw[ne,natDegree_pow] at m
  omega
 apply f.uDLx z hz N T tn nd td
 obtain ⟨v,e⟩:=j.j2
 have g:B*j.P+(j.B₀^2*f.Y1^2+zc47 q z*j.B₁^2*f.Y0^2+j.B₀*j.B₁*(f.msg z)^2)=
   f.H^2*(B*v):=by
  rw[msg,add_pow_char _ _ 2]
  unfold B zc47
  linear_combination (j.B₀+C (z^q)^2*j.B₁)*e
 have r:=congrArg derivative g
 rw[derivative_add,ne,derivative_add,derivative_add,derivative_mul,uc9,
   uc9,zero_mul,mul_zero,zero_add,derivative_mul,uc9,
   derivative_mul,zc47,uc9,uc9,zero_mul,mul_zero,zero_add,mul_zero,
   add_zero,zero_add,derivative_mul (f:=j.B₀*j.B₁),te,uc9,mul_zero,add_zero,
   zero_mul,zero_add,derivative_mul (f:=f.H^2),uc9,zero_mul,zero_add] at r
 exact ⟨_,r⟩
end LinearJet
end ubr
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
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
 apply (uiP _).mp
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
 obtain ⟨g,u,v,gn,cop,e,e'⟩:=udK.split_pair active
 have flat:=j.uCEM sz
 rw[e,e',show g*u*(g*v)=g^2*(u*v) by ring,derivative_mul,
    uc9,zero_mul,zero_add] at flat
 have uv:=(mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ gn)
 obtain ⟨r₀,e0⟩:=sq_pair cop uv
 obtain ⟨r₁,e1⟩:=sq_pair cop.symm (by rw[mul_comm];exact uv)
 rw[e0,e1] at cop
 rw[e0] at e
 rw[e1] at e'
 have cp:IsCoprime r₀ r₁:=IsCoprime.mono
   (dvd_pow_self _ (by decide:2≠0)) (dvd_pow_self _ (by decide:2≠0)) cop
 have gd:g.natDegree≤366488:=by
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
  rw[derivative_add,uc9,add_zero,derivative_mul (f:=f.H^2),
    uc9,zero_mul,zero_add] at d
  by_contra n
  have lb:=natDegree_le_of_dvd (show f.H^2∣(g*j.P).derivative from ⟨_,d⟩) n
  rw[natDegree_pow] at lb
  have:=natDegree_derivative_le (g*j.P)
  have:=natDegree_mul_le.trans (Nat.add_le_add gd j.pd)
  have:=f.hd
  omega
 obtain ⟨L,hL⟩:=(uiP _).mp dz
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
  rw[uc9,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have ec:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))= (A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have dc:=congrArg derivative ec
 rw[uc9,derivative_mul,uc9,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),ufG,
  zero_mul,zero_add,derivative_mul (f:=U^4),ufG,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),uc9,uc9,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
 have cd:=(mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
 have ed:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[←gp]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have dd:=congrArg derivative ed
 simp only[derivative_add,derivative_mul,uc9,ufG,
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
    derivative_mul (f:=A*G*g),uc9,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),uc9,mul_zero,add_zero]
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
    uc9,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[rule,rule,rule]
  ring
 rw[e,mul_pow,←pow_mul]
 exact mul_dvd_mul_left _ d
theorem plane_z (z:K) (hz:z∈S) {D:ubN} (s:ubh D)
  (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1):
  delta s∣j.h z*(p.r z)^2*p.q0*s.R:=by
 let m:=j.h z*s.R
 have ea:=uk2 s 2
 have eb:=uk2 s 1
 rw[←a,j.ea z hz,show j.h z*j.A*s.R=j.A*m by unfold m;ring] at ea
 rw[←b,p.br z hz,show f.H*(j.h z*p.g*(p.r z)^2)*s.R=
  (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
  derivative_mul,uc9,zero_mul,zero_add] at eb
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
end ubr
end
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
local notation "L" => AlgebraicClosure K
local notation "ι" => algebraMap K L
theorem uDKo (j:f.LinearJet) (pa:udK.ueG S 84 f.a) (T:K[X]) (tn:T≠0)
 (V:Finset K) (sub:V⊆S) (sz:84*T.natDegree<V.card):
 ∃W⊆V,V.card≤W.card+84*T.natDegree ∧
  ∃B:K[X],∃m:K→K[X],B≠0∧∀z∈W,j.h z=B*m z∧IsCoprime (m z) T:=by
 obtain ⟨W,wv,n,all⟩:=pa.uABx ι sub (Finset.card_pos.mp (by omega))
  (fun z hz=>f.an z (sub hz)) T
 rw[mul_comm _ 84] at n
 have ws:=wv.trans sub
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<W.card by omega)
 have yn:=j.hn y (ws hy)
 let B:=EuclideanDomain.gcd (j.h y) (T^366488)
 have bn:B≠0:=ne_zero_of_dvd_ne_zero yn (EuclideanDomain.gcd_dvd_left _ _)
 have same (z:K) (hz:z∈W) (x:L) (a:0<v4 ι x T):v4 ι x (j.h z)=v4 ι x (j.h y):=by
  have r:=all z hz y hy x (Multiset.mem_toFinset.mpr ((mem_roots (mapN ι tn)).mpr ((vroot ι x tn).mp a)))
  have h:v4 ι x (f.a z)=v4 ι x (f.a y):=congrArg Nat.cast r
  rw[j.ea z (ws hz),j.ea y (ws hy),vmul _ _ (j.hn z (ws hz)) j.an,vmul _ _ yn j.an] at h
  exact add_right_cancel h
 have dv (z:K) (hz:z∈W):B∣j.h z:=by
  apply utX ι bn
  intro x _
  by_cases a:0<v4 ι x T
  ·rw[same z hz x a];exact vdvd ι x yn (EuclideanDomain.gcd_dvd_left _ _)
  have h:=vdvd ι x (pow_ne_zero 366488 tn) (show B∣T^366488 from EuclideanDomain.gcd_dvd_right _ _)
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
  have bd:=(udK.Square.vmax47 ι x _ yn).trans (Int.ofNat_le.mpr hd)
  have g:At4 ι x B (v4 ι x (j.h y)):=by
   rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (j.h y) (T^366488)]
   exact (((a4 ι x _).mul (a40 ι x _)).weaken (by omega)).add
    ((((a4 ι x T).pow 366488).mul (a40 ι x _)).weaken (by omega))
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
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitLinFixed60
end
section
section UnitLinPiece60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
theorem hdeg2 (r:f.Rich) (z:K) (hz:z∈S) (D:ubN)
  (a₀:f.a z=D.gj 2) (b₀:f.H*f.b z=D.gj 1) (c₀:f.c z=D.gj 0):
  (j.h z).natDegree+3*f.H.natDegree≤ cost D+6054816:=by
 let p:=r.P z
 let v:=j.A*p^4+f.H*j.B z*p^2+j.Pz z
 have fit:r.J z^3∣v:=by
  have jh:=r.jh z hz
  have jp:=r.jy z hz
  let u:=p+f.msg z
  have h:p=f.msg z+u:=by
   unfold u
   rw[add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have dsp:r.J z^3∣j.A*u^4:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by decide:3≤4)).trans (pow_dvd_pow_of_dvd jp _)) _
  have dp:r.J z^3∣f.H*j.B z*u^2:=by
   rw[pow_succ' _ 2]
   exact mul_dvd_mul (dvd_mul_of_dvd_left jh _) (pow_dvd_pow_of_dvd jp 2)
  have m:=dvd_add (dvd_add ((pow_dvd_pow_of_dvd jh 3).trans (j.local_eq z)) dsp) dp
  convert m using 1
  unfold v
  rw[h,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 have eq:f.a z*p^4+f.H*f.b z*p^2+f.c z=j.h z*v:=by
  rw[j.ea z hz,j.eb z hz,j.ec z hz]
  unfold v B Pz
  ring
 have n:j.h z*v≠0:=by rw[←eq];exact r.fn z hz
 have d:=natDegree_le_of_dvd fit (right_ne_zero_of_mul n)
 rw[natDegree_pow] at d
 obtain ⟨ax,bx,cx⟩:=degABC D
 rw[←a₀] at ax
 rw[←b₀] at bx
 rw[←c₀] at cx
 have b1:=natDegree_mul_le (p:=f.a z) (q:=p^4)
 have b2:=natDegree_mul_le (p:=f.H*f.b z) (q:=p^2)
 rw[natDegree_pow] at b1 b2
 have c:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max b1 b2)) cx)
 rw[eq,natDegree_mul (j.hn z hz) (right_ne_zero_of_mul n)] at c
 have:p.natDegree≤1048575:=r.pd z hz
 have:=r.jd z hz
 norm_num[wY] at c ax bx
 omega
namespace Pencil
variable {j} (p:j.Pencil)
theorem uAB4 (A:Finset I):loc A∣Ndom:=by
 rw[show Ndom=loc Finset.univ by unfold Ndom;rfl,←pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 exact loc_factor i _ (Finset.mem_univ _)
open uhr
theorem uCCh (s:ubh D) (C₀:K[X])
  (qe:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*
   (loc (peaks D)^4*C₀)^2):
  ∃A:Finset I,1476980≤A.card+D.n0+(loc (off s)).natDegree∧loc A∣s.UP*C₀:=by
 let A:=D.Az.filter fun i=>D.k i≠0∧i∉off s
 refine ⟨A,?_,?_⟩
 ·let zeroSet:=Finset.univ.filter fun i=>D.k i=0
  have sub:D.Az⊆A ∪ zeroSet ∪ off s:=by
   intro i hi
   by_cases mem:i∈off s
   ·exact Finset.mem_union_right _ mem
   apply Finset.mem_union_left
   by_cases z:D.k i=0
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,z,mem⟩)
  have size:1476980≤ D.Az.card:=D.hAz_card
  have h1:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2:=Finset.card_union_le A zeroSet
  have zd:zeroSet.card=D.n0:=by unfold zeroSet n0;congr 1
  rw[loc_deg,←zd]
  omega
 rw[←pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 obtain ⟨ia,kn,out⟩:=Finset.mem_filter.mp hi
 by_cases e:s.isU0 i
 ·exact dvd_mul_of_dvd_left (s.uAt9 i ia e) _
 have k:D.k i=1:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
   fun w=>e (Finset.mem_filter.mp w).2⟩)
 have miss (B:Finset I) (n:i∉B):(loc B).eval (BinaryIRSProfile.domain i)≠0:=by
  rw[loc,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun h=>n ((BinaryIRSProfile.domain.injective h).symm ▸ hl)
 have d:=s.uAWN i e
 simp only[k,one_ne_zero,ite_false,ite_true,pow_one] at d
 have z:(s.Q2.comp (X^2)).eval (BinaryIRSProfile.domain i)=0:=by
  rw[eval_comp,eval_pow,eval_X]
  exact dvd_iff_isRoot.mp d
 have mg:=miss (ueL s) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 have mp:=miss (peaks D) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 apply dvd_mul_of_dvd_right
 rw[dvd_iff_isRoot,IsRoot]
 rw[qe] at z
 simpa [eval_mul,eval_pow,miss _ out,mg,mp] using z
theorem r_split (hard:f.Hard) (z:K) (hz:z∈S)
  (gr:IsCoprime (p.r z) (Ndom*p.q0)):
  ∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
  u0.natDegree+2*(p.r z).natDegree≤202820∧3*(p.r z).natDegree+(j.h z).natDegree≤468130∧(j.h z).natDegree≤246684∧
  (∀K0:ℕ,K0+186842≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤106850∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤675427)∧
  2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1286575∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1497023:=by
 intro u0 a0 e0 cop0
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z hz
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z hz,n,zero_pow (by decide:2≠0),mul_zero]
 have cn:=(cop0.of_mul_right_right.mul_left (gr.of_mul_right_right.pow_left (m:=2)))
 have cp:=(cop0.of_mul_right_left.mul_left (gr.of_mul_right_left.pow_left (m:=2)))
 have nn:a0*u0≠0:=e0 ▸ j.hn z hz
 have un:=right_ne_zero_of_mul nn
 have sr:=pow_ne_zero 2 rn
 obtain ⟨u,eu⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 0))
 obtain ⟨v,ev⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 1))
 obtain ⟨w,ew⟩:=(uiP _).mp (ukK (D.gj 1*D.gj 0))
 obtain ⟨C0,nc,ic,deg⟩:=uBOI s u v w eu.symm ev.symm ew.symm
 obtain ⟨t⟩:=umv s
 have eq:discr (f.a z) (f.H*f.b z) (f.c z)=(u^2+v*w)^2:=by
  rw[discr,a,b,c,eu,ev,ew,add_pow_char _ _ 2,mul_pow]
 let m:=loc (ueL s)^2*loc (off s)^4*C0
 have dm:(j.h z*p.r z^2)^2∣delta s*m:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,show delta s*m=u^2+v*w by unfold m;rw[ic];ring,←eq]
  exact p.deal_z z hz
 have pl:=p.plane_z z hz s a b
 rw[e0,mul_assoc a0] at dm pl
 have uprod:u0*p.r z^2∣s.UP*m:=k_cover (left_ne_zero_of_mul nn) (mul_ne_zero un sr) dm pl cn
 have cg:=cp.of_isCoprime_of_dvd_right (uAB4 (ueL s))
 have co:=cp.of_isCoprime_of_dvd_right (uAB4 (off s))
 have hit:u0*p.r z^2∣s.UP*C0:=by
  apply (cg.pow_right.mul_right co.pow_right).dvd_of_dvd_mul_left
   (y:=loc (ueL s)^2*loc (off s)^4)
  convert uprod using 1
  unfold m
  ring
 have qe:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*C0^2:=by
  obtain ⟨ab,ac,bc⟩:=uuj s
  have hh:(u^2+v*w)^2=(delta s)^2*s.Q2.comp (X^2):=by
   rw[add_pow_char _ _ 2,mul_pow,←eu,←ev,←ew,ab,ac,bc]
   unfold delta ubh.Q2
   rw[add_comp,mul_comp,pow_comp]
   ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
  rw[←hh,ic]
  ring
 have pk:loc (peaks D)^8∣C0^2:=by
  have e:=peaks_Q s
  rw[qe] at e
  exact (mul_dvd_mul_iff_left (mul_ne_zero
   (pow_ne_zero _ (mul_ne_zero (udS _) (udS _)))
   (pow_ne_zero _ (udS _)))).mp e
 have pk4:loc (peaks D)^4∣C0:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul]
  exact pk
 obtain ⟨C',e⟩:=pk4
 have cn':C'≠0:=right_ne_zero_of_mul (show loc (peaks D)^4*C'≠0 by rw[←e];exact nc)
 rw[e] at qe deg hit
 obtain ⟨A,load,fa⟩:=uCCh s C' qe
 have ca:=cp.of_isCoprime_of_dvd_right (uAB4 A)
 have cp3:=cp.of_isCoprime_of_dvd_right (uAB4 (peaks D))
 have kept:u0*p.r z^2∣s.UP*C':=by
  rw[mul_left_comm] at hit
  exact cp3.pow_right.dvd_of_dvd_mul_left hit
 have d:=natDegree_le_of_dvd (ca.mul_dvd kept fa) (mul_ne_zero s.UP_ne_zero cn')
 rw[natDegree_mul (mul_ne_zero un sr) (udS _),natDegree_mul un sr,natDegree_pow,
  loc_deg,natDegree_mul s.UP_ne_zero cn'] at d
 have tc:=t.ld
 rw[←natDegree_mul (udS _) t.ln,←t.lu] at tc
 rw[natDegree_mul (pow_ne_zero _ (udS _)) cn',natDegree_pow,loc_deg,
  show (peaks D).card=D.n3 by unfold peaks n3;congr 1,loc_deg (low D),low_card] at deg
 have hj:=j.hdeg2 rich z hz D a b c
 unfold wY at tc
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨overall,strong,fund,short,gap,simul⟩:=cap
 rw[←a] at fund gap
 have paid:u0.natDegree+2*(p.r z).natDegree+4*D.n3+428410≤2*cost D+2*(D.n0+D.n1)+D.n0:=by omega
 have dc:=(degABC D).1
 rw[←a] at dc
 unfold low51
 clear * - lowd paid dc strong short hh hj overall fund gap
 have hsub:2097152-f.H.natDegree=D.n0+D.n1:=by omega
 refine ⟨by linarith,by linarith,by linarith,?_,by rw[hsub];linarith,by linarith⟩
 intro k ka kd
 rcases fund.2 with step|step <;> constructor <;> linarith
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
section
structure Good (z:K):Prop where
 mem:z∈S
 cop:IsCoprime (p.r z) f.H
 rn:p.r z≠0
 rem60:∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
   u0.natDegree+2*(p.r z).natDegree≤202820
 rg:2*(p.r z).natDegree≤202820
 hr:3*(p.r z).natDegree+(j.h z).natDegree≤468130
 hw:(j.h z).natDegree≤246684
 usJ:(j.h z).natDegree+f.H.natDegree≤2245177
 fund53:∀K0:ℕ,K0+186842≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤106850∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤675427
 bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1101568+(denominator (f.a z)).natDegree
 -- The same disjunction controls the second column after dividing out H.
 bg72:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1048577+(denominator (f.a z)).natDegree ∨
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   3386742+7*(denominator (f.a z)).natDegree
 pay51:2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1286575∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1497023
 aa51:(f.a z).natDegree+f.low51≤366488
 cc51:(f.c z).natDegree+f.low51≤4560788
 bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3710980≤2*f.H.natDegree
 pp:2*(f.a z).natDegree+5540304≤3*f.H.natDegree
 bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree≤366488
 py:j.P.natDegree+(j.h z).natDegree+f.low51≤2481812
 pw:j.P.natDegree+(j.h z).natDegree≤2463636
 aa71:4*((f.a z).natDegree+f.low51)+f.low51≤1048577+(denominator (f.a z)).natDegree ∨
  16*((f.a z).natDegree+f.low51)+f.low51≤3386742+7*(denominator (f.a z)).natDegree
 cc70:∀y∈S,(f.c y).natDegree+2*f.low51+(Twin.core47 (f.a z)).natDegree≤4615059
theorem gd:p.g.natDegree≤366488:=by
 by_cases n:j.B₀=0
 ·have u:p.r₀=0:=sq_eq_zero_iff.mp
     ((mul_eq_zero.mp (p.e0.symm.trans n)).resolve_left p.gn)
  have v:j.B₁≠0:=by
   intro h
   have m:=sq_eq_zero_iff.mp ((mul_eq_zero.mp (p.e1.symm.trans h)).resolve_left p.gn)
   have:=p.cop
   rw[u,m] at this
   exact this.isUnit_of_dvd (dvd_zero _)|>.ne_zero rfl
  exact (natDegree_le_of_dvd ⟨_,p.e1⟩ v).trans j.b1d
 exact (natDegree_le_of_dvd ⟨_,p.e0⟩ n).trans j.b0d
theorem qn:p.q0≠0:=by
 intro e
 obtain ⟨T,te⟩:=(uiP _).mp e
 have d:f.H∣T^2:=by rw[←te];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have div:f.H∣j.A*p.g:=by
  apply (mul_dvd_mul_iff_left f.hn).mp
  rw[show f.H*(j.A*p.g)=j.A*f.H*p.g by ring,te,←sq]
  exact pow_dvd_pow_of_dvd ((f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp d) 2
 have cap:=(natDegree_le_of_dvd div (mul_ne_zero j.an p.gn)).trans
  (natDegree_mul_le.trans (Nat.add_le_add j.ad p.gd))
 have:=f.hd
 omega
theorem pair_r (hq:q=1∨q=2) {y z:K} (h:y≠z):IsCoprime (p.r y) (p.r z):=by
 have unit:=uoh hq h
 have en:IsUnit (x q y-x q z):=by
  have e:(x q y-x q z)^2=zc47 q y-zc47 q z:=by
   rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rfl
  rw[←e,sq] at unit
  exact isUnit_of_mul_isUnit_left unit
 exact udK.uAcl p.cop en
theorem clean (hq:q=1∨q=2) (T:Finset K) (u:K[X]) (un:u≠0):
  ∃ U⊆T,T.card≤ U.card+u.natDegree∧∀ z∈U,IsCoprime (p.r z) u:=by
 have good {z y:K} (h:z≠y) {X₀:K[X]} (_d:X₀∣u)
   (z0:X₀∣p.r z) (y0:X₀∣p.r y):=(p.pair_r hq h).isUnit_of_dvd' z0 y0
 obtain ⟨U,sub,sz,e⟩:=udK.uAwL un p.r T good
 exact ⟨U,sub,sz,fun z hz=> (e z hz).symm⟩
theorem p_count (hard:f.Hard) (hq:q=1∨q=2):
  (S.filter fun z=> (min 2463636 (2481812-f.low51))< j.P.natDegree+(j.h z).natDegree).card≤3:=by
 let T:=S.filter fun z=> (min 2463636 (2481812-f.low51))< j.P.natDegree+(j.h z).natDegree
 by_contra! h
 change 3< T.card at h
 obtain ⟨z,hz,maxh⟩:=Finset.exists_min_image T (fun x=> (j.h x).natDegree)
  (Finset.card_pos.mp (by omega:0< T.card))
 have n:j.P≠0:=by
  intro e
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hz
  rw[e,natDegree_zero] at v
  have w:=f.ad z u
  rw[j.ea _ u,natDegree_mul (j.hn z u) j.an] at w
  have:=f.hd
  unfold low51 at v
  omega
 have cap (y:K) (hy:y∈T):
   (ugz (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0).natDegree≤ f.H.natDegree+(min 2463636 (2481812-f.low51))-(j.h z).natDegree:=by
  have u:=(Finset.mem_filter.mp hy).1
  obtain ⟨_,_,rich,rt⟩:=hard
  obtain ⟨_,D,s,_,_,cy,h,cap,_,_⟩:=rt y u
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have c:=(degABC D).2.2
  rw[←cy] at c
  norm_num[wY] at c
  have:=cap.1
  have:=cap.2.1
  unfold low51
  have eq:ugz (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0=j.Pz y:=by unfold ugz Pz;ring
  rw[eq]
  by_cases v:j.Pz y=0
  ·simp[v]
  rw[show f.c y=j.h y*j.Pz y from j.ec y u,natDegree_mul (j.hn y u) v] at c
  have:=maxh y hy
  omega
 have d:=(uwj hq (by omega:4≤ T.card) cap).2.1
 rw[natDegree_mul f.hn n] at d
 have:=f.hd
 have:=(Finset.mem_filter.mp hz).2
 omega
end
section
theorem good_many (hard:f.Hard) (hq:q=1∨q=2) (hs:70000000≤ S.card):
  ∃ U:Finset K,S.card≤ U.card+10000000∧∀z∈U,p.Good z:=by
 obtain ⟨U,sub,sz,gr⟩:=p.clean hq S _ (mul_ne_zero ndomN p.qn)
 let B:=S.filter fun z=> (min 2463636 (2481812-f.low51))< j.P.natDegree+(j.h z).natDegree
 refine ⟨U \ B,?_,?_⟩
 ·have bc:B.card≤3:=p_count (j:=j) hard hq
  have gh:U.card≤(U \ B).card+B.card:=Finset.card_le_card_sdiff_add_card
  have qd:p.q0.natDegree≤_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
  have cap:=(natDegree_mul_le (p:=Ndom) (q:=p.q0)).trans (Nat.add_le_add udu.le qd)
  omega
 intro z hz
 obtain ⟨u,v⟩:=Finset.mem_sdiff.mp hz
 have t:=sub u
 have all:=p.r_split hard z t (gr z u)
 obtain ⟨rg,hr,hw,fund,pay⟩:=all 1 (j.h z) (mul_one _).symm isCoprime_one_left
 rw[natDegree_one,zero_add] at rg
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,_,other71⟩:=rt z t
 have cp:IsCoprime (p.r z) f.H:=(gr z u).of_mul_right_left.of_isCoprime_of_dvd_right ⟨rich.l,rich.hl.symm⟩
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z t,n,zero_pow (by decide:2≠0),mul_zero]
 have bd:=f.bd z t
 rw[p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
  natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
 have pp:2*(f.a z).natDegree+5540304≤3*f.H.natDegree:=by
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  rw[a]
  have:=cap.2.1
  have:=cap.1
  have:=(degABC D).1
  omega
 have bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3710980≤2*f.H.natDegree:=by
  have:=f.hd
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have:=cap.2.1
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have a51:=(degABC D).1
 have c51:=(degABC D).2.2
 rw[←a] at a51
 rw[←c] at c51
 unfold wY at c51
 have b51:=cap.1
 have usJ:(j.h z).natDegree+f.H.natDegree≤2245177:=by
  have hj:=j.hdeg2 rich z t D a b c
  have:=cap.2.1
  have:=cap.1
  omega
 have bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1101568+(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=cap.2.2.1.1
  rw[←a] at cc
  unfold low51
  omega
 have bg72:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1048577+(denominator (f.a z)).natDegree ∨
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   3386742+7*(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=cap.2.2.1.2
  rw[←a] at cc
  unfold low51
  clear * - hh d cc
  omega
 have lim:j.P.natDegree+(j.h z).natDegree≤min 2463636 (2481812-f.low51):=by
  by_contra! h
  apply v
  exact Finset.mem_filter.mpr ⟨t,lt_of_not_ge (by omega)⟩
 have:=f.hd
 unfold low51 at lim
 refine ⟨t,cp,rn,fun _ _ a b=>(all _ _ a b).1,rg,hr,hw,usJ,fund,bg53,bg72,pay,by unfold low51;omega,by unfold low51;omega,bg2,pp,bd,by unfold low51;omega,by omega,?_,?_⟩
 ·have capA:=cap.2.2.1.2
  rw[←a] at capA
  unfold low51
  omega
 intro y hy
 have uAcn:=other71 y hy
 -- Both alternatives in the fundamental cost estimate improve the
 -- constant column when the core of the leading column is large.
 have fee:=cap.2.2.1.2
 have gap:=cap.2.2.2.2
 rw[←a] at fee gap
 have eq:=Twin.unP _ (f.an z t)
 unfold low51
 clear * - fee gap eq uAcn a51 hh
 rcases fee with u|u <;> omega
def xh (z:K):=j.h z*p.r z
def d (z y:K):=(p.xh z*p.xh y).derivative
def wt (z y:K):=(p.r z)^2*(p.r y)^2*p.d z y
theorem dd (z y:K):(p.d z y).natDegree≤(j.h z).natDegree+(p.r z).natDegree+
  ((j.h y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem xhd {z:K} (hz:p.Good z):(p.xh z).natDegree≤306586:=by
 have:=hz.bg
 have:=hz.hw
 have:=hz.rg
 have:=hz.hr
 apply natDegree_mul_le.trans
 omega
theorem Ld {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree≤1415062:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg
 omega
theorem Ld51 {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+623672≤f.H.natDegree:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg2
 omega
end
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
theorem u7Z (hard:f.Hard) {z:K} (hz:p.Good z):
 (f.a z).natDegree+2*f.low51≤384664 ∧
 (f.c z).natDegree+2*f.low51≤4578964 ∧
 (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.low51≤384664:=by
 obtain ⟨_,_,_,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,_⟩:=rt z hz.mem
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨a1,b1,c1⟩:=degABC D
 rw[←a] at a1
 rw[←c] at c1
 rw[←b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 have:=cap.2.1
 have:=cap.1
 unfold wY at b1 c1
 unfold low51
 omega
theorem ld60 (hard:f.Hard) {z:K} (hz:p.Good z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+f.low51≤1433238:=by
 have d:=natDegree_mul_le (p:=p.g) (q:=j.P)
 rw[p.lp,natDegree_pow] at d
 have:=hz.py
 have:=(p.u7Z hard hz).2.2
 omega
theorem net72 (hard:f.Hard) {z:K} (hz:p.Good z) (B u:K[X])
 (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0)):
  3*(j.h z).natDegree≤348437+3*f.low51+B.natDegree∧
  100*u.natDegree≤7916628+72*f.low51 ∧
  (f.a z).natDegree+3*u.natDegree≤552540+f.low51 ∧
  (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3*u.natDegree≤552540+2*f.low51 ∧
  (f.c z).natDegree+3*u.natDegree≤4746840+f.low51:=by
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,forced,_⟩:=rt z hz.mem
 have nn:B*u≠0:=eu ▸ j.hn z hz.mem
 have eqh:=congrArg natDegree eu
 rw[natDegree_mul (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn)] at eqh
 have du:u∣D.f1.eval D.P:=by
  rw[fp_eq,←a,←b,←c,j.ea z hz.mem,j.eb z hz.mem,j.ec z hz.mem,eu]
  refine ⟨B*(j.A*D.P^4+f.H*(j.B₀+zc47 q z*j.B₁)*D.P^2+
    (j.C₀+zc47 q z*f.H*j.P+zc47 q z^2*j.C₁)),by ring⟩
 obtain ⟨R,er⟩:=du
 have nr:u*R≠0:=by rw[←er];exact D.u0K
 have val (i:I) (hi:i∈D.Az):(X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣R:=by
  have g:=D.uABc i hi
  rw[er] at g
  have co:IsCoprime (X-C (BinaryIRSProfile.domain i)) u:=
   cop.of_mul_right_left.symm.of_isCoprime_of_dvd_left
    (show X-C (BinaryIRSProfile.domain i)∣Ndom by rw[show Ndom=loc Finset.univ by unfold Ndom;rfl];exact loc_factor i _ (Finset.mem_univ _))
  exact co.pow_left.dvd_of_dvd_mul_left g
 have ld:=utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
   R (right_ne_zero_of_mul nr) _ val
 have sa:D.a1+3*D.a2+5*D.a3≤R.natDegree:=by
  have e:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3≤D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[e];apply le_trans _ ld;apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 have charge:u.natDegree+236640+2*D.n3≤cost D+3*D.n0+2*D.n1:=by
  have top:=D.uAGb
  rw[er,natDegree_mul (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)] at top
  have sz:1476980≤D.Az.card:=D.hAz_card
  have cnt:=D.u9z
  have lim:=D.a_le_n
  clear * - sa top sz cnt lim forced
  unfold cost wY at *
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have hj:=j.hdeg2 rich z hz.mem D a b c
 have paid:u.natDegree+2*(p.r z).natDegree≤202820:=hz.rem60 _ _ eu cop
 obtain ⟨overall,strong,fund,short,gap,simul⟩:=cap
 have l:f.low51=D.n0+D.n1:=by unfold low51;omega
 rw[l]
 have joint:cost D+3*u.natDegree≤552540+(D.n0+D.n1):=by
  linarith only [short,charge,Nat.zero_le D.n0,Nat.zero_le D.n1,Nat.zero_le D.n3]
 obtain ⟨a1,b1,c1⟩:=degABC D
 rw[←a] at a1
 rw[←c] at c1
 rw[←b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 unfold wY at b1 c1
 clear * - hh hj eqh charge strong short overall lowd a1 b1 c1 joint
 refine ⟨by linarith,by linarith,by omega,by omega,by omega⟩

theorem net65 (hard:f.Hard) {z:K} (hz:p.Good z) (B u:K[X])
 (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0)):
  3*(j.h z).natDegree≤348437+3*f.low51+B.natDegree∧
  100*u.natDegree≤7916628+72*f.low51:=by
 have q:=p.net72 hard hz B u eu cop
 exact ⟨q.1,q.2.1⟩
/-- Recover the common factor even at roots of the squarefree grid.
The two contact polynomials have an extra copy of the overlap there. -/
private theorem uDHl {H B N T J:K[X]} (hs:Squarefree H) (nb:B≠0)
 (bt:B^2∣T) (bn:∀D:K[X],D∣H → D∣B → B*D^2∣H*N)
 (m:K[X]) (hit:N^2+T^2*m^2=H^2*J):B^2∣J:=by
 letI:NormalizedGCDMonoid K[X]:=Classical.choice inferInstance
 let D:=GCDMonoid.gcd H B
 let A:=H/D
 let C₀:=B/D
 have dh:D∣H:=GCDMonoid.gcd_dvd_left _ _
 have db:D∣B:=GCDMonoid.gcd_dvd_right _ _
 have dn:D≠0:=ne_zero_of_dvd_ne_zero nb db
 have eh:H=D*A:=(EuclideanDomain.mul_div_cancel' dn dh).symm
 have eb:B=D*C₀:=(EuclideanDomain.mul_div_cancel' dn db).symm
 have cp:IsCoprime A C₀:=isCoprime_div_gcd_div_gcd nb
 have sd:Squarefree (D*A):=eh ▸ hs
 have ad:IsCoprime A D:=(squarefree_mul_iff.mp sd).1.symm.isCoprime
 have ab:IsCoprime A B:=by rw[eb]; exact ad.mul_right cp
 have vn:B*D∣N:=by
  have v:=bn D dh db
  rw[eh,show B*D^2=D*(B*D) by ring,mul_assoc D A N] at v
  exact (ab.mul_right ad).symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left dn).mp v)
 have vt:B*D∣T:=(show B*D∣B^2 by rw[sq];exact mul_dvd_mul_left _ db).trans bt
 have q:(B*D)^2∣H^2*J:=by
  rw[←hit]
  exact dvd_add (pow_dvd_pow_of_dvd vn _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd vt _) _)
 rw[eh,mul_comm B D,mul_pow,mul_pow,mul_assoc (D^2) (A^2) J] at q
 have qa:B^2∣A^2*J:=(mul_dvd_mul_iff_left (pow_ne_zero 2 dn)).mp q
 exact ab.symm.pow_left.pow_right.dvd_of_dvd_mul_left qa

/-- The entire residual polynomial retains four powers of the common factor. -/
private theorem uCRk {B T J:K[X]} (bt:B^2∣T) (bj:B^2∣J) (m A H C:K[X]):
 B^4∣T^4*m+A*H*J^2+C*T^2*J:=by
 have t:B^4∣T^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul]
  exact pow_dvd_pow_of_dvd bt 2
 have j:B^4∣J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul]
  exact pow_dvd_pow_of_dvd bj 2
 refine dvd_add (dvd_add ?_ ?_) ?_
 ·exact dvd_mul_of_dvd_left (t.trans (pow_dvd_pow T (by decide:2≤4))) _
 ·exact dvd_mul_of_dvd_right j _
 ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right t _) _

theorem uDLz (hard:f.Hard) {z:K} (hz:p.Good z) (N T:K[X]) (tn:T≠0)
 (nd:N.natDegree+f.low51≤1433244+(j.h z).natDegree)
 (td:T.natDegree+f.low51≤384664+(j.h z).natDegree)
 (B u:K[X]) (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0))
 (bt:B^2∣T) (bn:∀D:K[X],D∣f.H → D∣B → B*D^2∣f.H*N) (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2];ring
 obtain ⟨m,me⟩:=j.local_eq z
 let W:=j.A*N^4+f.H*j.B z*T^2*N^2+j.Pz z*T^4
 let R:=T^4*m+j.A*f.H*J^2+j.B z*T^2*J
 have dvd:W=f.H^3*R:=by
  unfold W R
  rw[F,E]
  linear_combination T^4*me
 have nb:B≠0:=left_ne_zero_of_mul (eu ▸ j.hn z hz.mem:B*u≠0)
 have bj:B^2∣J:=uDHl f.hs nb bt bn (f.msg z) e
 have br:B^4∣R:=uCRk bt bj m j.A f.H (j.B z)
 have n:W≠0:=by
  intro w
  apply f.noRoot z hz.mem N T tn
  rw[j.ea z hz.mem,show f.b z=j.h z*j.B z from j.eb z hz.mem,show f.c z=j.h z*j.Pz z from j.ec z hz.mem]
  unfold W at w
  linear_combination j.h z*w
 have d:f.H^3*B^4∣W:=by rw[dvd];exact mul_dvd_mul_left _ br
 have top:=natDegree_le_of_dvd d n
 rw[natDegree_mul (pow_ne_zero _ f.hn) (pow_ne_zero _ nb),natDegree_pow,natDegree_pow] at top
 obtain ⟨_,saved,jointA,jointB,jointC⟩:=p.net72 hard hz B u eu cop
 have eu':(j.h z).natDegree=B.natDegree+u.natDegree:=by
  have ne:B*u≠0:=eu ▸ j.hn z hz.mem
  rw[eu,natDegree_mul nb (right_ne_zero_of_mul ne)]
 -- Keep both the width and the joint cost, so the coprime charge
 -- can use its sharp intercept even when there are many low sites.
 obtain ⟨ad₂,cd₂,bb₂⟩:=p.u7Z hard hz
 have ad:=hz.aa51
 have cd:=hz.cc51
 have bb:=hz.bg
 have aa:=hz.usJ
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.low51=2097152:=by unfold low51;omega
 rw[j.ea z hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at ad ad₂ jointA
 have a:2*(j.A*N^4).natDegree<6*f.H.natDegree+8*B.natDegree:=by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have b:2*(f.H*j.B z*T^2*N^2).natDegree<6*f.H.natDegree+8*B.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*j.B z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*j.B z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=j.B z)
  have b0:=(natDegree_mul_le (p:=p.g) (q:=p.r z^2))
  rw[natDegree_pow] at b0
  rw[←p.r2] at b0
  rw[natDegree_pow] at d h
  omega
 have c:2*(j.Pz z*T^4).natDegree<6*f.H.natDegree+8*B.natDegree:=by
  by_cases v:j.Pz z=0
  ·simp only[v,zero_mul,natDegree_zero];omega
  rw[show f.c z=j.h z*j.Pz z from j.ec z hz.mem,natDegree_mul (j.hn z hz.mem) v] at cd cd₂ jointC
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have d1:=natDegree_add_le (j.A*N^4) (f.H*j.B z*T^2*N^2)
 have d2:=natDegree_add_le (j.A*N^4+f.H*j.B z*T^2*N^2) (j.Pz z*T^4)
 unfold W at top
 omega
end Pencil
end LinearJet
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitLinPiece60
end
