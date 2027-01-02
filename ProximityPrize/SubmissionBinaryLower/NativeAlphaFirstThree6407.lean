import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY ujA VE
open Fl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2400000
set_option maxRecDepth 6600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(a:K[X])(b:a≠0):ji a≠0:=
 fun z=>b ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma foZ(x:K)(a b u:K[X])(c:u≠0)
  (f:u^2=(a*b).derivative)(n:ℕ)
  (h:2*n<=a.rootMultiplicity x+b.rootMultiplicity x):n<=u.rootMultiplicity x:=by
 have g:a≠0:=fun z=>pow_ne_zero 2 c (by rw[f,z,zero_mul,derivative_zero])
 have j:b≠0:=fun z=>pow_ne_zero 2 c (by rw[f,z,mul_zero,derivative_zero])
 have d:rationalDerivative (ji (a*b))=(ji u)^2:=by
  rw[ufU,<-f,map_pow]
 have e:=usS x (nz _ (mul_ne_zero g j))
  (d.symm ▸ pow_ne_zero _ (nz _ c)) (2*(n:ℤ)) (by rw[ord_algebraMap,rootMultiplicity_mul (mul_ne_zero g j)];omega)
 rw[d,tI x (nz _ c),ord_algebraMap] at e
 omega
private lemma mfM(x:K){a b u v:E}(h:a≠0)(k:b≠0)
  (n m e d:ℤ)(g:n<=ord x a)(j:m<=ord x b)
  (l:u=0\/e<=ord x u)(o:v=0\/d<=ord x v)
  (f:a*u+b*v≠0):min (n+e) (m+d)<=ord x (a*u+b*v):=by
 have first:a*u=0\/n+e<=ord x (a*u):=by
  by_cases z:u=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x h z]
  exact Or.inr (add_le_add g (l.resolve_left z))
 have c:b*v=0\/m+d<=ord x (b*v):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x k z]
  exact Or.inr (add_le_add j (o.resolve_left z))
 exact uhn x f first c
lemma l6o{D:kA}(S:pX D)
  (i:I)(d:D.k i=3)
  (e:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (N:D.gj 1≠0)(p q r:K[X])(H:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(G:q^2=(D.gj 2*D.gj 1).derivative)
  (T:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  let y:=C (D.y i)
  let V:=Ec S+ji y
  let P:=ji (p+q*y)
  let Q:=ji q
  let R:=ji (r+q*y^2)
  (P=0\/3<=ord x P)/\2<=ord x Q/\(R=0\/4<=ord x R) /\
   (V≠0->(P=0\/7<=2*ord x P+ord x V) /\
    5<=2*ord x Q+ord x V/\(R=0\/9<=2*ord x R+ord x V)):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let u:=S.R+δ*y
 let V:=Ec S+ji y
 let P:=p+q*y
 let R:=r+q*y^2
 let c:=D.f1.eval y
 have A:(D.gj 2).rootMultiplicity x=1:=(u2c i d e).2.2.2
 have B:3<=(D.gj 1).rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff N).mpr (ul2 (D:=D) i)
  rw[d] at h
  exact h
 have t (f:c≠0):5<=c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff f).mpr (uqS i)
  rw[d] at h
  exact h
 have w:P^2=(D.gj 2*c).derivative:=(urZ p q r y p2 G T).1
 have J:R^2=(D.gj 1*c).derivative:=(urZ p q r y p2 G T).2
 have W:ji P=0\/3<=ord x (ji P):=by
  by_cases g:P=0
  ·exact Or.inl (by rw[g,map_zero])
  have f:c≠0:=fun z=>pow_ne_zero 2 g (by rw[w,z,mul_zero,derivative_zero])
  right
  rw[ord_algebraMap]
  exact_mod_cast foZ x (D.gj 2) c P g w 3 (by have h:=t f;omega)
 have R0:ji R=0\/4<=ord x (ji R):=by
  by_cases j:R=0
  ·exact Or.inl (by rw[j,map_zero])
  have f:c≠0:=fun z=>pow_ne_zero 2 j (by rw[J,z,mul_zero,derivative_zero])
  right
  rw[ord_algebraMap]
  exact_mod_cast foZ x (D.gj 1) c R j J 4 (by have h:=t f;omega)
 have F:2<=ord x (ji q):=by
  rw[ord_algebraMap]
  exact_mod_cast foZ x (D.gj 2) (D.gj 1) q H G 2 (by omega)
 refine⟨W,F,R0,?_⟩
 intro s
 change V≠0 at s
 have L:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have M:V=ji u/ji δ:=by
  unfold V u
  change ji S.R/ji δ+ji y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ L]<;>ring
 have U:u≠0:=fun z=>s (by rw[M,z,map_zero,zero_div])
 have o:(X-C x)^8∣y-C (D.y i):=by
  unfold y
  rw[sub_self]
  exact dvd_zero _
 obtain⟨dc,db,da⟩:=u0q S i (by omega) y derivative_C o
 have l:ji P=0\/7<=2*ord x (ji P)+ord x V:=by
  by_cases g:P=0
  ·exact Or.inl (by rw[g,map_zero])
  have f:c≠0:=fun z=>pow_ne_zero 2 g (by rw[w,z,mul_zero,derivative_zero])
  have h:=uw6 x (D.gj 2) c u δ P (2*D.k i-4) (2*D.k i)
   U L g w da dc
  rw[<-M,d] at h
  right
  rw[ord_algebraMap]
  apply le_trans _ h
  have b:=t f
  apply le_min<;>omega
 have n:ji R=0\/9<=2*ord x (ji R)+ord x V:=by
  by_cases j:R=0
  ·exact Or.inl (by rw[j,map_zero])
  have f:c≠0:=fun z=>pow_ne_zero 2 j (by rw[J,z,mul_zero,derivative_zero])
  have h:=uw6 x (D.gj 1) c u δ R (2*D.k i-2) (2*D.k i)
   U L j J db dc
  rw[<-M,d] at h
  right
  rw[ord_algebraMap]
  apply le_trans _ h
  have b:=t f
  apply le_min<;>omega
 have m:5<=2*ord x (ji q)+ord x V:=by
  let a:=ji (D.gj 2)
  let b:=ji (D.gj 1)
  let ad:=rationalDerivative (a*V)
  let bd:=rationalDerivative (b*V)
  have O:(ji q)^2*V=a*bd+b*ad:=eiR S q G (D.y i)
  have qN:=mul_ne_zero (pow_ne_zero 2 (nz _ H)) s
  have a1:1<=ord x a:=by dsimp only[a];rw[ord_algebraMap,A];exact le_rfl
  have b3:3<=ord x b:=by dsimp only[b];rw[ord_algebraMap];exact_mod_cast B
  obtain⟨u,v⟩:=u4x S i (by omega)
  rw[d] at u v
  have h:=mfM x (nz _ D.GV) (nz _ N) 1 3 4 2 a1 b3 v u (O ▸ qN)
  rw[<-O,sC x (pow_ne_zero 2 (nz _ H)) s,tI x (nz _ H)] at h
  exact h
 exact⟨l,m,n⟩
