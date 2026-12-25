import ProximityPrize.SubmissionBinaryLower.JointEight63
import ProximityPrize.SubmissionBinaryLower.JointLayer64
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 6100
section
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

/-- When the sites miss more than k roots of U, the only coefficient of
degree at most k that can make J*b divisible by U is zero. -/
private theorem missedRoots66 (J U:K[X]) (jn:J≠0) (ys:U.Separable) (sites:Finset L)
   (k:ℕ) (mass:Mass (J^(2^3)) U sites < (U.natDegree:ℤ)-k)
   (cover:((U.map jK).roots.toFinset) ⊆ sites)
   (b:K[X]) (db:b.natDegree≤k) (div:U∣J*b):b=0:=by
 by_contra bn
 let R:=(U.map jK).roots.toFinset
 have card:R.card=U.natDegree:=by
  unfold R
  rw[Multiset.toFinset_card_of_nodup (nodup_roots ys.map),
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
 let t (x:L):ℤ:=if 0<ord x (ext (planeMap (J^(2^3)))) then ord x (ext (planeMap U)) else 0
 have low (x:L) (_:x∈sites):0≤t x:=by
  unfold t
  rw[extended_polynomial_order,extended_polynomial_order]
  split <;> omega
 have small:(∑x∈R,t x)≤Mass (J^(2^3)) U sites:=
   Finset.sum_le_sum_of_subset_of_nonneg cover (fun x hx _ => low x hx)
 have bound:(∑ _x∈R,(1:ℤ))≤∑x∈R,(t x+((b.map jK).rootMultiplicity x:ℤ)):=by
  apply Finset.sum_le_sum
  intro x hx
  have uy: (U.map jK).eval x=0:=(mem_roots (ys.map (f:=jK)).ne_zero).mp
    (Multiset.mem_toFinset.mp hx)
  have both:(J.map jK).eval x*(b.map jK).eval x=0:=by
   obtain ⟨a,ha⟩:=div
   rw[←eval_mul,←Polynomial.map_mul,ha,Polynomial.map_mul,eval_mul,uy,zero_mul]
  unfold t
  rw[extended_polynomial_order,extended_polynomial_order]
  rcases mul_eq_zero.mp both with jz|bz
  ·have jp:0<((J^(2^3)).map jK).rootMultiplicity x:=by
    apply (rootMultiplicity_pos (map_ne_zero (pow_ne_zero _ jn))).mpr
    change ((J^(2^3)).map jK).eval x=0
    rw[Polynomial.map_pow,eval_pow,jz,zero_pow (by decide)]
   have up:0<(U.map jK).rootMultiplicity x:=(rootMultiplicity_pos (ys.map (f:=jK)).ne_zero).mpr uy
   split <;> omega
  ·have bp:0<(b.map jK).rootMultiplicity x:=(rootMultiplicity_pos (map_ne_zero bn)).mpr bz
   split <;> omega
 rw[Finset.sum_const,nsmul_eq_mul,mul_one,card,Finset.sum_add_distrib,←Nat.cast_sum] at bound
 have cap:=sum_rootMultiplicity_le_natDegree (W:=b.map jK) R
 rw[natDegree_map] at cap
 omega

/-- For a dense set of shared roots we keep its lower bound. Otherwise
the unused roots separate the two coefficients in each of 22 layers. -/
theorem middleEight66 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L)
  (cover:((alphaY (C A.eta) B.num B.den).map jK).roots.toFinset ⊆ sites):
  let U:=alphaY (C A.eta) B.num B.den
  66000≤(U.natDegree:ℤ) ∨ (U.natDegree:ℤ)-5500≤Mass (A.secondG B) U sites ∨
    96*Mass (A.secondG B) U sites≤2097152+35*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,jEq,uEq,dy,_,_,bound⟩:=prepareExact66 A B 3 J e jn en gd ed num sites low3 high3 65536
   (by decide) (linear_degree emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 by_cases high:66000≤U.natDegree
 ·left;omega
 right
 by_cases dense:(U.natDegree:ℤ)-5500≤Mass (A.secondG B) U sites
 ·exact Or.inl dense
 right
 have drop (b:K[X]) (db:b.natDegree≤5500) (div:S.U∣S.J*b):b=0:=by
  have ys:U.Separable:=alphaY_separable (c:=C A.eta) B.coprime
  rw[jEq,uEq] at div
  rw[gd] at dense
  exact missedRoots66 J U jn ys sites 5500 (lt_of_not_ge dense) cover b db
    (dvd_trans (dvd_mul_left _ _) div)
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 have hd:(linear emb high3).natDegree=65536:=linear_degree emb high3 16 (by decide) (by decide +kernel)
 let M:=max 7562 ((71036+21*S.U.natDegree)/32)
 have cut:=f.layer66 hd 2062 5500 21 32 M drop (by omega) (by unfold M;omega) (by decide)
    (by decide) (by unfold M;omega) (by decide)
 have pay:=bound M cut
 unfold M at pay
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
