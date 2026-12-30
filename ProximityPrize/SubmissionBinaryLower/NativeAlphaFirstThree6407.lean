import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ujA udk
open ucB ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma nz (a:K[X])(b:a≠0):planeMap a≠0:=
 fun z=> b ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma uAc2 (x:K)(a b u:K[X])(un:u≠0)(c:u^2=(a*b).derivative)(n:ℕ)(h:2*n<= a.rootMultiplicity x+b.rootMultiplicity x):n<= u.rootMultiplicity x:=by
 have f:a≠0:=fun z=> pow_ne_zero 2 un (by rw[c,z,zero_mul,derivative_zero])
 have g:b≠0:=fun z=> pow_ne_zero 2 un (by rw[c,z,mul_zero,derivative_zero])
 have d:rationalDerivative (planeMap (a*b))=(planeMap u)^2:=by
  rw[ufU,<-c,map_pow]
 have e:=usS x (nz _ (mul_ne_zero f g))
  (d.symm ▸ pow_ne_zero _ (nz _ un)) (2*(n:ℤ)) (by rw[ord_algebraMap,rootMultiplicity_mul (mul_ne_zero f g)];omega)
 rw[d,ord_pow x (nz _ un),ord_algebraMap] at e;omega
private lemma uD1d (x:K) {a b u v:E}(i:a≠0)(k:b≠0)(n m d c:ℤ)(h:n<= ord x a)(j:m<= ord x b)(uN:u=0\/d<= ord x u)(l:v=0\/c<= ord x v)(g:a*u+b*v≠0):min (n+d) (m+c)<= ord x (a*u+b*v):=by
 have f:a*u=0\/n+d<= ord x (a*u):=by
  by_cases z:u=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x i z];exact Or.inr (add_le_add h (uN.resolve_left z))
 have e:b*v=0\/m+c<= ord x (b*v):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x k z];exact Or.inr (add_le_add j (l.resolve_left z))
 exact uhn x g f e
lemma uCax {D:ubN}(S:ubh D)(i:I)(f:D.k i=3)(aa:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(w:D.gj 1≠0)(p q r:K[X])(n:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(m:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let V:=planeValue S+planeMap y;let P:=planeMap (p+q*y);let Q:=planeMap q;let R:=planeMap (r+q*y^2)
  (P=0\/3<= ord x P)/\2<= ord x Q/\(R=0\/4<= ord x R) /\
   (V≠0->(P=0\/7<=2*ord x P+ord x V) /\
    5<=2*ord x Q+ord x V/\(R=0\/9<=2*ord x R+ord x V)):=by
 let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let δ:=S.p.comp (X^2);let u:=S.R+δ*y;let V:=planeValue S+planeMap y;let P:=p+q*y;let R:=r+q*y^2;let c:=D.f1.eval y;have A:(D.gj 2).rootMultiplicity x=1:=(u2c i f aa).2.2.2
 have B:3<=(D.gj 1).rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff w).mpr (ul2 (D:=D) i);rw[f] at h;exact h
 have j (cn:c≠0):5<= c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff cn).mpr (uqS i);rw[f] at h;exact h
 have l:P^2=(D.gj 2*c).derivative:=(urZ p q r y p2 m r2).1;have o:R^2=(D.gj 1*c).derivative:=(urZ p q r y p2 m r2).2
 have P0:planeMap P=0\/3<= ord x (planeMap P):=by
  by_cases d:P=0
  .exact Or.inl (by rw[d,map_zero])
  have cn:c≠0:=fun z=> pow_ne_zero 2 d (by rw[l,z,mul_zero,derivative_zero])
  right
  rw[ord_algebraMap];exact_mod_cast uAc2 x (D.gj 2) c P d l 3 (by have h:=j cn;omega)
 have R0:planeMap R=0\/4<= ord x (planeMap R):=by
  by_cases e:R=0
  .exact Or.inl (by rw[e,map_zero])
  have cn:c≠0:=fun z=> pow_ne_zero 2 e (by rw[o,z,mul_zero,derivative_zero])
  right
  rw[ord_algebraMap];exact_mod_cast uAc2 x (D.gj 1) c R e o 4 (by have h:=j cn;omega)
 have Q0:2<= ord x (planeMap q):=by
  rw[ord_algebraMap];exact_mod_cast uAc2 x (D.gj 2) (D.gj 1) q n m 2 (by omega)
 refine ⟨P0,Q0,R0,?_⟩;intro g;change V≠0 at g;have s:δ≠0:=fun z=> S.hp ((uhb _).mp z)
 have t:V=planeMap u/planeMap δ:=by
  unfold V u;change planeMap S.R/planeMap δ+planeMap y=_;rw[map_add,map_mul,add_div];field_simp[nz _ s]<;>ring
 have un:u≠0:=fun z=> g (by rw[t,z,map_zero,zero_div])
 have af:(X-C x)^8∣y-C (D.y i):=by
  unfold y;rw[sub_self];exact dvd_zero _
 obtain ⟨dc,db,da⟩:=u0q S i (by omega) y derivative_C af
 have ab:planeMap P=0\/7<=2*ord x (planeMap P)+ord x V:=by
  by_cases d:P=0
  .exact Or.inl (by rw[d,map_zero])
  have cn:c≠0:=fun z=> pow_ne_zero 2 d (by rw[l,z,mul_zero,derivative_zero])
  have h:=uw6 x (D.gj 2) c u δ P (2*D.k i-4) (2*D.k i)
   un s d l da dc
  rw[<-t,f] at h
  right
  rw[ord_algebraMap];apply le_trans _ h;have b:=j cn;apply le_min<;>omega
 have ae:planeMap R=0\/9<=2*ord x (planeMap R)+ord x V:=by
  by_cases e:R=0
  .exact Or.inl (by rw[e,map_zero])
  have cn:c≠0:=fun z=> pow_ne_zero 2 e (by rw[o,z,mul_zero,derivative_zero])
  have h:=uw6 x (D.gj 1) c u δ R (2*D.k i-2) (2*D.k i)
   un s e o db dc
  rw[<-t,f] at h
  right
  rw[ord_algebraMap];apply le_trans _ h;have b:=j cn;apply le_min<;>omega
 have ac:5<=2*ord x (planeMap q)+ord x V:=by
  let a:=planeMap (D.gj 2);let b:=planeMap (D.gj 1);let ad:=rationalDerivative (a*V);let bd:=rationalDerivative (b*V);have qP:(planeMap q)^2*V=a*bd+b*ad:=uAiy S q m (D.y i);have qN:=mul_ne_zero (pow_ne_zero 2 (nz _ n)) g;have a1:1<= ord x a:=by dsimp only[a];rw[ord_algebraMap,A];exact le_rfl
  have b3:3<= ord x b:=by dsimp only[b];rw[ord_algebraMap];exact_mod_cast B
  obtain ⟨u,v⟩:=u4x S i (by omega)
  rw[f] at u v;have h:=uD1d x (nz _ D.ucc) (nz _ w) 1 3 4 2 a1 b3 v u (qP ▸ qN);rw[<-qP,ord_mul x (pow_ne_zero 2 (nz _ n)) g,ord_pow x (nz _ n)] at h;exact h
 exact ⟨ab,ac,ae⟩
