import ProximityPrize.SubmissionBinaryLower.BlockDarbouxChart51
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
theorem fourRatio60 {n:ℕ} (u:E→ E) (an:A≠0)
  (ac:A.natDegree≤ n) (bc:B.natDegree≤ n)
  (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (ay:skewY A B=0) (ax:skewX A B=0) (s:Finset E)
  (byZ:∀y∈s,V(y) B=V(y) A*(u y)^2) :
  ∃ C F:BiPoly K,C≠0∧C.natDegree≤ n∧F.natDegree≤ n ∧
    ∀y∈s,V(y) F=V(y) C*(u y):=by
 obtain ⟨B',A',c,rel,rfl,rfl⟩:=UniqueFactorizationMonoid.exists_reduced_factors' B A an
 have ca:=mul_ne_zero_iff.mp an
 obtain ⟨u₀,v₀⟩:=remove c A' B' ca.1 ay ax
 obtain ⟨ya,xa,yb,xb⟩:=flatPair ca.2 rel.symm u₀ v₀
 obtain ⟨a,rfl⟩:=square_of_flat root A' ya xa
 obtain ⟨b,rfl⟩:=square_of_flat root B' yb xb
 have aa:a≠0:=fun e=>ca.2 (by rw[e,zero_pow (by decide:(2:ℕ)≠0)])
 refine ⟨c*a,c*b,mul_ne_zero ca.1 aa,?_,?_,?_⟩
 ·rw[natDegree_mul ca.1 ca.2,natDegree_pow] at ac
  exact natDegree_mul_le.trans (by omega)
 ·by_cases bn:b=0
  ·simp[bn]
  rw[natDegree_mul ca.1 (pow_ne_zero 2 bn),natDegree_pow] at bc
  exact natDegree_mul_le.trans (by omega)
 ·intro y hy
  have e:=byZ y hy
  simp only[map_mul,map_pow] at e ⊢
  apply CharTwo.add_eq_zero.mp
  apply (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp
  rw[CharTwo.add_sq,mul_pow,mul_pow,mul_pow]
  linear_combination V(y) c*e +
   (V(y) c^2*V(y) a^2*(u y)^2)*CharTwo.two_eq_zero (R:=E)
include N in
theorem fourthCompat60 (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (byZ:V(y) B=V(y) A*Z h d y^4):
  V(y) (h*skewX A B+f*skewY A B)=0 ∧
  V(y) (h*(B*J51 h f A-A*J51 h f B))=V(y) (skewY A B)*Z h d y:=by
 constructor
 ·have eq:h*skewX A B+f*skewY A B=A*D51 h f B-B*D51 h f A:=by
   unfold skewX skewY D51;ring
  rw[eq,map_sub,map_mul,map_mul,evD N y dy,evD N y dy,byZ,d.m1,(d.pow4 _).1,mul_zero,zero_add]
  ring
 have b:=evJ N y dy B
 have a:=evJ N y dy A
 rw[byZ,d.m2,(d.pow4 _).1,(d.pow4 _).2.1,mul_zero,mul_zero,add_zero,zero_add] at b
 unfold Z at b
 unfold skewY
 simp only[map_mul,map_sub,byZ,Z]
 linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^4*a
include N in
theorem fourthDrop60 (p:Plane51 h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (an:A≠0) (ac:A.natDegree≤248) (bc:B.natDegree≤248)
  (many:12000< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^4) :
  ∃ F g:BiPoly K,Recovered d h f F g 1300 s:=by
 have cmp (y:E) (ys:y∈s):=fourthCompat60 N p y (dy y ys) (byZ y ys)
 by_cases sy:skewY A B=0
 ·have sx:skewX A B=0:=by
   apply (mul_eq_zero.mp _).resolve_left hn
   have bd:(skewX A B).natDegree≤496 :=
    ds ((dm ac ((degdx B).trans bc)).trans (by decide))
      ((dm bc ((degdx A).trans ac)).trans (by decide))
   apply sep ((dm hm bd).trans_lt (by omega:501<s.card))
   intro y ys
   have eq:=(cmp y ys).1
   rw[sy,mul_zero,add_zero] at eq
   exact eq
  obtain ⟨C,F,cn,cc,fc,y⟩:=fourRatio60 (fun y=>Z h d y^2) an ac bc root sy sx s
    (fun y hy=>by rw[←pow_mul];exact byZ y hy)
  obtain ⟨T,U,tn,td,ud,q⟩:=squareDrop N p hn root hm fm cn cc fc s (by omega) dy y
  exact recover N p hn root hm fm T U tn (td.trans (by decide:_≤1285)) (ud.trans (by decide)) s (by omega) dy q
 have da:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans ac)
 have db:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bc)
 have bd:(skewY A B).natDegree≤1285:=ds ((dm ac db).trans (by decide)) ((dm bc da).trans (by decide))
 have ja:=degJ hm fm A
 have jb:=degJ hm fm B
 have sj:=(natDegree_sub_le (B*J51 h f A) (A*J51 h f B)).trans
   (max_le_max (dm bc ja) (dm ac jb))
 exact recover N p hn root hm fm _ _ sy bd ((dm hm sj).trans (by omega))
   s (by omega) dy (fun y hy=>(cmp y hy).2)
include N in
theorem eightCompat61 (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
  (byZ:V(y) B=V(y) A*Z h d y^8):
  V(y) (h*skewX A B+f*skewY A B)=0 ∧
  V(y) (h*(B*J51 h f A-A*J51 h f B))=V(y) (skewY A B)*Z h d y:=by
 have p8:Z h d y^8=(Z h d y^2)^4:=by ring
 constructor
 ·have eq:h*skewX A B+f*skewY A B=A*D51 h f B-B*D51 h f A:=by
   unfold skewX skewY D51;ring
  rw[eq,map_sub,map_mul,map_mul,evD N y dy,evD N y dy,byZ,p8,d.m1,(d.pow4 _).1,mul_zero,zero_add]
  ring
 have b:=evJ N y dy B
 have a:=evJ N y dy A
 rw[byZ,p8,d.m2,(d.pow4 _).1,(d.pow4 _).2.1,mul_zero,mul_zero,add_zero,zero_add,←p8] at b
 unfold Z at b
 unfold skewY
 simp only[map_mul,map_sub,byZ,Z]
 linear_combination -V(y) A*V(y) h*b+V(y) A*V(y) h*(V(y) h^3*d.d2 y)^8*a
include N in
theorem eightDrop61 (p:Plane51 h f) (hn:h≠0)
  (root:∀ a:K[X],a.derivative=0 → ∃ z,a=z^2)
  (hm:h.natDegree≤5) (fm:f.natDegree≤5)
  (an:A≠0) (ac:A.natDegree≤124) (bc:B.natDegree≤124)
  (many:12000< s.card)
  (dy:∀y∈s,V(y) f=V(y) h*d.d1 y)
  (byZ:∀y∈s,V(y) B=V(y) A*Z h d y^8) :
  ∃ F g:BiPoly K,Recovered d h f F g 1300 s:=by
 have cmp (y:E) (ys:y∈s):=eightCompat61 N p y (dy y ys) (byZ y ys)
 by_cases sy:skewY A B=0
 ·have sx:skewX A B=0:=by
   apply (mul_eq_zero.mp _).resolve_left hn
   have bd:(skewX A B).natDegree≤248 :=
    ds ((dm ac ((degdx B).trans bc)).trans (by decide))
      ((dm bc ((degdx A).trans ac)).trans (by decide))
   apply sep ((dm hm bd).trans_lt (by omega:253<s.card))
   intro y ys
   have eq:=(cmp y ys).1
   rw[sy,mul_zero,add_zero] at eq
   exact eq
  obtain ⟨C,F,cn,cc,fc,y⟩:=fourRatio60 (fun y=>Z h d y^4) an ac bc root sy sx s
    (fun y hy=>by rw[←pow_mul];exact byZ y hy)
  exact fourthDrop60 N p hn root hm fm cn (cc.trans (by decide)) (fc.trans (by decide)) many dy y
 have da:=(natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans ac)
 have db:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bc)
 have bd:(skewY A B).natDegree≤1285:=ds ((dm ac db).trans (by decide)) ((dm bc da).trans (by decide))
 have ja:=degJ hm fm A
 have jb:=degJ hm fm B
 have sj:=(natDegree_sub_le (B*J51 h f A) (A*J51 h f B)).trans
   (max_le_max (dm bc ja) (dm ac jb))
 exact recover N p hn root hm fm _ _ sy bd ((dm hm sj).trans (by omega))
   s (by omega) dy (fun y hy=>(cmp y hy).2)
