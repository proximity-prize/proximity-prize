import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section _Merged_ShortOct72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
local notation "jK" => algebraMap K L
private lemma dju {a:K[X]} (b:a≠0):ji a≠0:=
 (_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr b
private lemma mjj {F:Type*} [Field F] [CharP F 2] {u v a b c:F}
 (e:a≠0) (f:b≠0) (h:u*b^128=a^4*v+c^128):
 v / b^128=(u+(c/b)^128)/a^4:=by
 have d:=pow_ne_zero 128 f
 rw[div_pow,div_eq_div_iff d (pow_ne_zero 4 e),add_mul,div_mul_cancel₀ _ d,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]

lemma hWo (J e:K[X]) (R:e≠0) (y:A.tA B=J^(2^5)) (l:B.den=e^(2^5)):
 let k:=ext (A.Rq B)
 let G:=ext (ji J)/ext (ji e)
 (∃ P T:EL,P≠0/\(∀x,0≤ord x P)/\jO P<64 ∧
     k/rationalDerivative k=P+(T^8)^8) ∧
 (∃ L₀:EL,G+L₀^8≠0->128*jO (G+L₀^8) ≤ max 1023 (jO k)):= by
 intro k G
 let f:=ext (ji J)
 let d:=ext (ji e)
 let j:=ext (ji (C A.gamma))
 let g:=ext (A.Rq B)
 have r:=agf (C_ne_zero.mpr A.gamma_ne)
 have M:=agf R
 have I:rationalDerivative g=d^128:=by
  dsimp only[g,d]
  rw[aZU,l,map_pow,map_pow,←pow_mul]
  rfl
 have D:jF*B.den^4=(C A.gamma)^4*Kr (C A.eta) B.num B.den+(A.tA B)^4:=B.amW
 rw[y,l,←pow_mul e,←pow_mul J,show (2:ℕ)^5*4=128 from rfl] at D
 have h:=congrArg (fun p:K[X]=>ext (ji p)) D
 simp only[map_mul,map_pow,map_add] at h
 have S:g/rationalDerivative g=(ext (ji jF)+(f/d)^128)/j^4:=by
  rw[I]
  apply mjj (a:=j) (b:=d) (c:=f) r M
  dsimp only[g,CQ.Rq,f,j,d]
  rw[l]
  exact h
 constructor
 ·
  obtain⟨q,o,s,m,_,u⟩:=usP (5+1) (by omega)
  have w:q≠0:=by intro O;rw[O,natDegree_zero] at s;omega
  obtain⟨t,H⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(5+1)) (by positivity)
  let c:=algebraMap L[X] EL (C t)
  have F:c^(2^(5+1))=j^4:=by
   change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4
   rw[extend_algebraMap,Polynomial.map_C,←map_pow,←map_pow,H,map_pow,map_pow]
  let V:=(ext (ji o)+(f/d)^(2^(6-5)))/c
  refine⟨ext (ji q)/j^4,V,div_ne_zero (agf w) (pow_ne_zero 4 r),?_,?_,?_⟩
  ·intro x
   rw[Xq x (agf w) (pow_ne_zero 4 r),tI x r,uiZ,LD]
   simp
  ·rw[ufz (agf w) (pow_ne_zero 4 r),El r,
      uec jK _ (dju w),uec jK _ (dju (C_ne_zero.mpr A.gamma_ne))]
   simp only[ji,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero]
   norm_num at m
   exact_mod_cast m
  ·rw[S,u,map_add,map_add,map_pow,map_pow,←pow_mul V,show 8*8=(2:ℕ)^(5+1) from rfl]
   dsimp only[V]
   rw[div_pow _ c,F,Z5.bcE,←pow_mul (f/d),show (2:ℕ)^(6-5)*2^(5+1)=128 by decide,
       ←add_div,add_assoc]
 obtain⟨q,o,s,m,_,u⟩:=usP 10 (by decide)
 have w:q≠0:=by intro O;rw[O,natDegree_zero] at s;omega
 let v:=ext (ji o)
 let z:=ext (ji q)
 refine⟨v,?_⟩
 intro N
 change f/d+v^8≠0 at N
 have i:g≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have Q:rationalDerivative g≠0:=by rw[I];exact pow_ne_zero 128 M
 have U:(f/d+v^8)^128=z+j^4*(g/rationalDerivative g):=by
  rw[S,mul_div_cancel₀ _ (pow_ne_zero _ r),u,map_add,map_pow,map_add,map_pow]
  change (f/d+v^8)^(2^7)=z+(z+v^1024+(f/d)^128)
  rw[Z5.bcE,←pow_mul,←add_assoc,←add_assoc,CharTwo.add_self_eq_zero,zero_add,add_comm]
  rfl
 have H:=pow_ne_zero 128 N
 rw[U] at H
 have W:=ukm H
 rw[←U,El N,EU (pow_ne_zero _ r) (div_ne_zero i Q),
    El r,ufz i Q,I,El M] at W
 have ge:0≤jO d:=by
  dsimp only[d]
  rw[uec jK _ (dju R),spatialDegree_algebraMap]
  exact Int.natCast_nonneg _
 have ga:jO j=0:=by
  dsimp only[j]
  rw[uec jK _ (dju (C_ne_zero.mpr A.gamma_ne)),spatialDegree_algebraMap,natDegree_C]
  rfl
 have gl:jO z<1024:=by
  dsimp only[z]
  rw[uec jK _ (dju w),spatialDegree_algebraMap]
  norm_num at m
  exact_mod_cast m
 change 128*jO (f/d+v^8)≤max 1023 (jO g)
 norm_num at W
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end _Merged_ShortOct72
section ProofsAffineRatio72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {Y₀ M U f C₀:FractionRing (Polynomial F)}




lemma hUS {l:ℕ} (s:Split Y₀) (g:M≠0) (d:∂ M≠0) (h:l<4)
 (m:M/∂ M+Y₀/∂ Y₀=U^(2^l)) (du:∂ U≠0):
 jO ((∂ U)^(2^l)/(M/∂ M)) ≤ 0:= by
 obtain⟨P,W,q,_,n,j,f,e⟩:=Xd s _ h m du
 have k:=div_ne_zero g d
 have p:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ j
 have a:=ukm p
 rw[e,El j,Nat.cast_pow,Nat.cast_ofNat] at a
 have c:∂ W≠0:=by rw[f];exact du
 have b:=ujh W c
 rw[f] at b
 have o:=eiV g d
 rw[ufz (pow_ne_zero _ du) k,El du,
   Nat.cast_pow,Nat.cast_ofNat]
 clear*-h n a b o
 interval_cases l <;> norm_num at * <;> omega

end ProximityPrize.SubmissionBinaryLower.T60.Z5
end ProofsAffineRatio72

section ProofsOctBounds72
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60.jig
open Polynomial ubQ
open scoped Classical Matrix
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {M P Q W Y₀ U f:FractionRing F[X]}

/-- Eighth powers constrain the residue of every order,including at poles. -/
lemma hSt (x:F) (h:M≠0) (d:P≠0) (e:Q≠0) (a:W≠0)
    (p0:0≤ord x P) (k:∂ M=W^8) (g:Q^8=M+W^8*P):
    ord x M%8≤1/\ord x M/8≤ord x Q/\ord x M/8≤ord x W:= by
  have l:∂ M≠0:=by rw[k];exact pow_ne_zero _ a
  have o:=ugV x h l
  rw[k,tI x a] at o
  have m:M+W^8*P≠0:=g ▸ pow_ne_zero _ e
  have f:=ulG x h (mul_ne_zero (pow_ne_zero 8 a) d) m
  rw[←g,tI x e,sC x (pow_ne_zero 8 a) d,tI x a] at f
  norm_num at o f
  have b:min (8*ord x Q) (8*ord x W+ord x P) ≤ ord x M:= by
    have c:Q^8+W^8*P=M:=by rw[g,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have j:=ulG x (pow_ne_zero 8 e) (mul_ne_zero (pow_ne_zero 8 a) d)
      (show Q^8+W^8*P≠0 by rwa[c])
    rw[tI x e,sC x (pow_ne_zero 8 a) d,tI x a,c] at j
    norm_num at j
    omega
  clear*-o f b p0
  omega

lemma lMp (j:M≠0) (g:P≠0) (c:Q≠0) (a:W≠0)
    (k:jO P<64) (e:∂ M=W^8) (d:Q^8=M+W^8*P):
    8*jO Q≤jO M+63/\8*jO W≤jO M:= by
  have f:∂ M≠0:=by rw[e];exact pow_ne_zero _ a
  have o:=ujh _ f
  rw[e,El a] at o
  have h:M+W^8*P≠0:=by rw[←d];exact pow_ne_zero _ c
  have b:=ukm h
  rw[←d,El c,EU (pow_ne_zero 8 a) g,
    El a] at b
  norm_num at o b
  omega

structure cPw (Y₀ f Q W T V:E):Prop where
  deg:8*jO (Q+T^8*W)≤jO (Y₀*f)+63/\8*jO W≤jO (Y₀*f)
  site: ∀ x:F,let m:=ord x (Y₀*f)
    m%8≤1/\m/8≤ord x (Q+T^8*W)/\m/8≤ord x W
  KI: ∀ x:F,Z5.aqf Y₀ f x->let n:=ord x Y₀+ord x (f+1)
    n%8≤1/\n/8≤ord x Q/\n/8≤ord x (W+V^8)

lemma hWC {T V:E} (s:Z5.Split Y₀) (l:∂ f≠0) (e:∂ (Y₀*f)=W^8) (m:∂ W≠0)
    (G:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^8) (du:∂ U≠0) (q:P≠0)
    (B:∀ x:F,0≤ord x P) (A:jO P<64) (C:Y₀/∂ Y₀=P+(T^8)^8)
    (u:∂ Y₀=(V^8)^8):
    cPw Y₀ f (U*W) W T V:= by
  have d:=Z5.nz m
  have H:=pow_ne_zero 8 d
  have D:=Z5.nz du
  have p:=mul_ne_zero s.nz (Z5.nz l)
  have n:(U*W)^8=Y₀*f+W^8*(Y₀/∂ Y₀):=by
    rw[mul_pow,←G,e,add_mul,div_mul_cancel₀ _ H,mul_comm (Y₀/∂ Y₀)]
  have t (a:E):∂ (a^8)=0:=by rw[show (8:ℕ)=4*2 by decide,pow_mul,Z5.uzS]
  have r:U*W+T^8*W≠0:=by
    rw[←add_mul];exact mul_ne_zero (Z5.nz (by rw[Z5.bmD (t T)];exact du)) d
  have b:(U*W+T^8*W)^8=Y₀*f+W^8*P:=by
    rw[show (8:ℕ)=2^3 from rfl,Z5.bcE]
    change (U*W)^8+(T^8*W)^8=_
    rw[n,C,mul_add,mul_pow (T^8),mul_comm ((T^8)^8),add_assoc,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]
    rfl
  refine⟨lMp p q r d A e b,fun x=>hSt x p q r d (B x) e b,?_⟩
  intro x c
  obtain⟨v,_,y,_,_⟩:=c
  have I:W+V^8≠0:=Z5.nz (by rw[Z5.bmD (t V)];exact m)
  have g:=div_ne_zero s.nz s.dy
  have z:0≤ord x (Y₀/∂ Y₀):=by rw[Xq x s.nz s.dy,y,sub_zero];exact v
  have o:f+1≠0:=Z5.nz (by rw[Z5.bmD Z5.derivative_one];exact l)
  have k:∂ (Y₀*(f+1))=(W+V^8)^8:=by
    rw[mul_add,mul_one,ufR,e,u]
    exact(Z5.bcE W (V^8) 3).symm
  have j:(U*W)^8=Y₀*(f+1)+(W+V^8)^8*(Y₀/∂ Y₀):=by
    have w:(W+V^8)^8=W^8+∂ Y₀:=by rw[u];exact Z5.bcE W (V^8) 3
    rw[w,add_mul,mul_div_cancel₀ _ s.dy,mul_add Y₀ f,mul_one,n]
    rw[add_assoc (Y₀*f),add_comm _ Y₀,←add_assoc Y₀,CharTwo.add_self_eq_zero,zero_add]
  have h:=hSt x (mul_ne_zero s.nz o) g (mul_ne_zero D d) I z k j
  rw[sC x s.nz o] at h
  exact h
