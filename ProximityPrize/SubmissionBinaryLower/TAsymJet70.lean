import ProximityPrize.SubmissionBinaryLower.Root67
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}

/-- The constant row only needs degree deg(e) to clear its denominator.
Use longer coefficient polynomials there than on the row containing h. -/
private def rect70 (h u v:F[X]) (k:Bool → ℕ) (i:Σ b:Bool,Bool × Fin (k b+1)):F[X] :=
 pick h 1 i.1 * pick u v i.2.1 * Polynomial.X^i.2.2.val

private theorem independent70 {u v:F[X]} (k:Bool → ℕ) (hn:h≠0) (un:u≠0)
  (uc:IsCoprime u v) (dv:v.natDegree≤u.natDegree)
  (dk:∀ i,k i<u.natDegree) (du:u.natDegree+k false<h.natDegree)
  (w:(Σ b:Bool,Bool × Fin (k b+1)) → F) (ne:w≠0) :
  (∑ i,C (w i)*rect70 h u v k i)≠0:=by
 let r (i j:Bool):=row (fun t:Fin (k i+1)=>w ⟨i,j,t⟩)
 let q (i:Bool):=∑ j,pick u v j*r i j
 have top:(q false).natDegree<h.natDegree:=by
  apply lt_of_le_of_lt _ du
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add
   (by unfold pick;split;exact le_rfl;exact dv) (row_deg _))
 have eq:(∑ i,C (w i)*rect70 h u v k i)=∑ i,pick h 1 i*q i:=by
  rw[Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold q
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold rect70
  ring
 rw[eq]
 intro z
 have qz:=pair_zero hn (isCoprime_one_right) q top z
 apply ne
 funext ⟨i,j,t⟩
 exact row_zero _ (pair_zero un uc (r i) ((row_deg _).trans_lt (dk i)) (qz i) j) t

theorem Frame.asym70 (f:Frame S P D h l p) (hd:h.natDegree=D) (c k0 k1 M:ℕ)
  (cc:max S.e.natDegree p.natDegree≤c) (dk:k0<S.U.natDegree)
  (du:S.U.natDegree+k0<D) (bound:S.e.natDegree+k0≤c+k1)
  (le:k1≤k0) (low:3≤P) (high:D+S.U.natDegree+k1<(M+1)*3)
  (count:(c+k1+1)*3<2*(k0+1)+2*(k1+1)):Cut S M:=by
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at hd;omega
 let k:Bool→ℕ:=fun b=>if b then k1 else k0
 let d:Bool→ℕ:=fun b=>if b then c else S.e.natDegree
 have e0:Packed S 1 0 S.e.natDegree (1:F[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega

 let R:=rect70 h S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+k1) (R z):=by
  have a:Packed S 1 0 (d z.1) (pick h 1 z.1):=by
   cases z.1
   ·exact e0
   ·exact e1
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  have bd:d z.1+k z.1≤c+k1:=by cases z.1;exact bound;exact le_rfl
  have t:=z.2.2.isLt
  simpa [R,rect70] using ((a.mul b).shift z.2.2.val).raise
   (show d z.1+0+z.2.2.val≤c+k1 by omega)
 have top (z):(R z).natDegree≤D+S.U.natDegree+k1:=by
  have b:(pick S.U (S.e^S.ℓ) z.2.1).natDegree≤S.U.natDegree:=by
   unfold pick;split;exact le_rfl;exact dv
  have a:(pick h 1 z.1).natDegree+k z.1≤D+k1:=by
   cases z.1 <;>simp [pick,k,hd] <;>omega
  apply natDegree_mul_le.trans
  have m:=natDegree_mul_le (p:=pick h 1 z.1) (q:=pick S.U (S.e^S.ℓ) z.2.1)
  rw[natDegree_X_pow]
  have t:=z.2.2.isLt
  omega
 have cnt:(c+k1+1)*3<Fintype.card (Σ b:Bool,Bool × Fin (k b+1)):=by
  simp [Fintype.card_sigma,Fintype.sum_bool,k];omega
 have sm:∀i,k i<S.U.natDegree:=by intro i;unfold k;split <;>omega
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R 1 S.ℓ (c+k1) 3 _ pk top
  (independent70 k hn f.un f.redU dv sm (by change _+k0<h.natDegree;omega)) (by rwa [f.len]) cnt
 exact ⟨3,by decide,g,gn,dg.trans_lt high,w⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
section
set_option maxRecDepth 6000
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
/-- Keep the degree of the denominator in the asymmetric interpolation bound. -/
theorem joint8Rate72 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  4*(B.den.natDegree:ℤ)+16≤(U.natDegree:ℤ) ∧
  (2097152≤34*(U.natDegree:ℤ)+4*(B.den.natDegree:ℤ) ∨ 96*Mass (A.secondG B) U sites≤2097152+33*(U.natDegree:ℤ)+8*(B.den.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (linear_degree emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 norm_num at dz
 refine ⟨by omega,?_⟩
 by_cases hi:2097152≤34*S.U.natDegree+4*B.den.natDegree
 ·left;omega
 right
 have hd:(linear emb high3).natDegree=65536:=linear_degree emb high3 16 (by decide) (by decide +kernel)
 let c:=S.U.natDegree/32
 let k0:=2*c+S.e.natDegree
 let k1:=c+2*S.e.natDegree
 let M:=(65536+S.U.natDegree+k1)/3
 have pos:=f.un
 have nz:0<S.U.natDegree:=by omega
 have cut:=f.asym70 hd c k0 k1 M
  (by unfold c;omega) (by unfold k0 c;omega) (by unfold k0 c;omega)
  (by unfold k0 k1;omega) (by unfold k0 k1 c;omega) (by decide)
  (by unfold M;omega) (by unfold k0 k1;omega)
 have v:=bound _ (f.witness cut)
 unfold M k1 c at v
 omega
theorem joint8Asym70 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  2097152≤34*(U.natDegree:ℤ)+4*(B.den.natDegree:ℤ) ∨ 96*Mass (A.secondG B) U sites≤2097152+35*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨cap,hi|low⟩:=joint8Rate72 A B J e jn en gd ed num sites
 ·exact .inl hi
 ·right
  dsimp only[U]
  omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
