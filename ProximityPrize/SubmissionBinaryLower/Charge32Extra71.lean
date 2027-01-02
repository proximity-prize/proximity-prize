import ProximityPrize.SubmissionBinaryLower.MassCancelG69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial
open scoped Classical BigOperators
noncomputable section
open ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma eea
  (d:∀ {S:Source K}{a:K[X]},Frame S 128 16384 (linear emb Kl) (linear emb Cz) a ->
    S.e.natDegree=0->S.U.natDegree=2048->Pb S 1800\/S.J.derivative.natDegree=0)
  (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(n:J≠0)(r:e≠0)(v:(J*e).derivative≠0)
  (y:A.tA B=J^(2^j))(o:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  ((2^j:ℕ):ℤ)=32->(U.natDegree:ℤ)=2048->(B.den.natDegree:ℤ)=0 ->
  Sw (A.tA B) U b<=1800\/(∑ x∈b,uf0 j J x)<=0:=by
 intro U H N D
 have I:j=5:=Nat.pow_right_injective (by decide:2>(1:ℕ))
    (show (2:ℕ)^j=2^5 by norm_num;omega)
 subst j
 obtain⟨S,a,f,ej,_,dy,sep,dz,bound⟩:=bNk A B 5 J e n r y o num b Cz Kl 16384
   (by decide) (Kt emb Cz 6 unQ.1 unQ.2) aHq
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 rcases d f (by omega) (by omega) with m|l
 ·left
  exact bound 1800 (f.witness m)
 right
 rw[ej] at l
 have z:e.natDegree=0:=by rw[o,natDegree_pow] at D;omega
 have u:(J*e).derivative.natDegree=0:=by
  rw[eq_C_of_natDegree_eq_zero z,derivative_mul,derivative_C,mul_zero,add_zero]
  have h:=natDegree_mul_le (p:=J.derivative) (q:=C (e.coeff 0))
  rw[l,natDegree_C] at h
  exact Nat.eq_zero_of_le_zero h
 have g:Function.Injective jK:=(algebraMap K L).injective
 have t:=(Polynomial.map_ne_zero_iff g).mpr n
 have w:=(Polynomial.map_ne_zero_iff g).mpr r
 have k:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[<- Polynomial.map_mul,derivative_map]
 have G:(J.map jK*e.map jK).derivative≠0:=by
  rw[k];exact(Polynomial.map_ne_zero_iff g).mpr v
 have c:=cNf (J.map jK) (e.map jK) t w G b
 rw[k,natDegree_map_eq_of_injective g,u,Nat.cast_zero] at c
 unfold uf0
 rw[<- Finset.mul_sum]
 exact mul_nonpos_of_nonneg_of_nonpos (by positivity) c
