import ProximityPrize.SubmissionBinaryLower.QuadraticFixed65
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
set_option linter.unusedSimpArgs false
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
local notation "θ" => (iterateFrobeniusEquiv K 2 7)
def chunk (j:ℕ) (p:K[X]):K[X]:=((contract 128 (X^(128-j)*p)).divX).map (θ).symm.toRingHom
theorem chunk_coeff {j:ℕ} (hj:j<128) (p:K[X]) (k:ℕ):
 (chunk j p).coeff k=(θ).symm (p.coeff (128*k+j)):=by
 rw[chunk,coeff_map,coeff_divX,coeff_contract (by decide:128≠0),coeff_X_pow_mul',ite_eq_left (by omega)]
 rw[show (k+1)*128-(128-j)=128*k+j by omega];rfl
theorem chop {j:ℕ} (hj:j<128) (p:K[X]):
 X*chunk j p=(contract 128 (X^(128-j)*p)).map (θ).symm.toRingHom:=by
 unfold chunk
 nth_rw 1 [←map_X (f:=(θ).symm.toRingHom)]
 rw[←Polynomial.map_mul]
 have eq:=(X_mul_divX_add (contract 128 (X^(128-j)*p)))
 rw[coeff_contract (by decide:128≠0),coeff_X_pow_mul',ite_eq_right (by omega),map_zero,add_zero] at eq
 rw[eq]
theorem chunk_mul {j:ℕ} (hj:j<128) (p q:K[X]):
 chunk j (p*q^128)=chunk j p*q:=by
 apply mul_left_cancel₀ (X_ne_zero (R:=K))
 rw[←mul_assoc X (chunk j p),chop hj,chop hj,←mul_assoc]
 have eq:q^128=expand K 128 (q.map (iterateFrobenius K 2 7)):=by
  simpa only[map_expand,show (2:ℕ)^7=128 by decide] using (map_iterateFrobenius_expand 2 q 7).symm
 rw[eq,contract_mul_expand (by decide:128≠0),Polynomial.map_mul,map_map]
 have a:(θ).symm.toRingHom.comp (iterateFrobenius K 2 7)=RingHom.id K:=by
  apply RingHom.ext;intro x
  exact (θ).symm_apply_apply x
 rw[a,map_id]
theorem chunk_add {j:ℕ} (hj:j<128) (p q:K[X]):
 chunk j (p+q)=chunk j p+chunk j q:=by
 apply Polynomial.ext;intro i
 rw[coeff_add,chunk_coeff hj,chunk_coeff hj,chunk_coeff hj,coeff_add,map_add]
theorem chunk_zero {j:ℕ} (hj:j<128):chunk j 0=0:=by
 apply Polynomial.ext;intro i
 rw[chunk_coeff hj,coeff_zero,map_zero,coeff_zero]
theorem chunk_drop {p:K[X]} (h:∀j,j<128→chunk j p=0):p=0:=by
 apply Polynomial.ext;intro i
 have u:=chunk_coeff (Nat.mod_lt i (by decide:0<128)) p (i/128)
 rw[h _ (Nat.mod_lt _ (by decide)),coeff_zero,Nat.div_add_mod] at u
 exact (θ).symm.injective (by rw[←u,coeff_zero,map_zero])
theorem chunk_bd {j:ℕ} (hj:j<128) {p:K[X]} {n:ℕ} (hp:p.natDegree<128*(n+1)):
 (chunk j p).natDegree≤n:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[chunk_coeff hj,coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
