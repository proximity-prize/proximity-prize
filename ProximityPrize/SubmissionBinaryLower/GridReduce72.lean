import ProximityPrize.SubmissionBinaryLower.GridProper72

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Grid72
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402SeedCoordinates
open B6402MixedDegree B6407TotalDegree B6407MixedTotal
local notation (priority := high) "X" => Polynomial.X
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {K I:Type} [Field K] [Fintype I]
local notation "BP" => BiPoly (Polynomial K)
local notation "CP" => ContactPoly (Polynomial K)
noncomputable section

variable {W q T:ℕ}

def apply72 (z:K) (P:K[X]) : CP →+* K[X]:=
 (evalRingHom P.derivative).comp ((Polynomial.mapRingHom (evalRingHom P)).comp
  (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (evalRingHom z)))))

theorem apply_eq (z:K) (P:K[X]) (G:CP) :
 apply72 z P G=evalContact (evalZContact G z) P:=rfl

theorem apply_H (z:K) (P:K[X]) (H:K[X][X]) :
 apply72 z P (C (C H))=H.map (evalRingHom z):=by
 simp [apply72]

theorem div_apply (z:K) (P:K[X]) (F:CP) (H:K[X][X]) (s:F.natDegree=1)
 (div:C H∣F.coeff 1) (van:apply72 z P F=0) :
 H.map (evalRingHom z)∣apply72 z P (C (F.coeff 0)):=by
 have h:F=C (F.coeff 0)+C (F.coeff 1)*X:=by
  conv_lhs=>rw[F.as_sum_range' 2 (by omega)]
  simp [Finset.sum_range_succ,← C_mul_X_pow_eq_monomial]
 rw[h,map_add,map_mul] at van
 rw[eq_neg_of_add_eq_zero_left van,←apply_H z P H]
 exact dvd_neg.mpr (dvd_mul_of_dvd_left (_root_.map_dvd (apply72 z P) (_root_.map_dvd C div)) _)

theorem deg_at (x:K) (H:K[X][X]) (cap:∀i,(H.coeff i).natDegree≤42*q):
 (H.eval (C x)).natDegree≤42*q:=by
 rw[eval_eq_sum_range]
 apply (natDegree_sum_le _ _).trans
 apply Finset.sup_le
 intro i _
 exact natDegree_mul_le.trans (by simpa only [←map_pow,natDegree_C,add_zero] using cap i)

theorem safe (x:I↪K) (size:Fintype.card I=2097152) (H:K[X][X]) (hn:H≠0)
 (grid:∀i,H.eval (C (x i))≠0) (cap:∀i,(H.coeff i).natDegree≤42*q):
 ∃ E:Finset K,E.card≤300000000*q ∧ ∀ z∉E,
  H.map (evalRingHom z)≠0 ∧ (H.map (evalRingHom z)).natDegree=H.natDegree ∧
   ∀ i,(H.map (evalRingHom z)).eval (x i)≠0:=by
 let places (i:I):=(H.eval (C (x i))).roots.toFinset
 refine ⟨H.leadingCoeff.roots.toFinset∪Finset.univ.biUnion places,?_,?_⟩
 ·apply (Finset.card_union_le _ _).trans
  have lead:H.leadingCoeff.roots.toFinset.card≤42*q:=
   (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap _))
  have body:(Finset.univ.biUnion places).card≤2097152*(42*q):=by
   calc
    _ ≤ ∑ i:I,(places i).card:=Finset.card_biUnion_le
    _ ≤ ∑ _i:I,42*q:=by
      apply Finset.sum_le_sum
      intro i _
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg_at _ H cap))
    _=_:=by simp[size,nsmul_eq_mul]
  omega
 intro z nz
 have lead:evalRingHom z H.leadingCoeff≠0:=by
  intro e
  exact nz (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr hn)).mpr e)))
 have h0:H.map (evalRingHom z)≠0:=by
  intro e
  apply lead
  rw[leadingCoeff,←coeff_map,e,coeff_zero]
 refine ⟨h0,natDegree_map_of_leadingCoeff_ne_zero _ lead,?_⟩
 intro i
 rw[P64Resultant.eval_map_eval_eq_eval_eval_C]
 intro z0
 apply nz
 exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
   ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots (grid i)).mpr z0)⟩)

theorem reduce72 [CharP K 2] (x:I↪K) (size:Fintype.card I=2097152)
 (F:CP) (H:K[X][X]) (hn:H≠0) (grid:∀i,H.eval (C (x i))≠0)
 (cap:∀i,(H.coeff i).natDegree≤42*q) (div:C H∣F.coeff 1) (s:F.natDegree=1)
 (u:Input K H.natDegree W q T) (wt:wdeg 1048575 (combine F H u)≤W+400*H.natDegree):
 GridReduce72 x F (combine F H u) 1048575 W q:=by
 obtain ⟨E,sz,clean⟩:=safe x size H hn grid cap
 refine ⟨E,sz,?_⟩
 intro z hz P pd van n rts high
 obtain ⟨hn',deg,holes⟩:=clean z hz
 have hd:H.map (evalRingHom z) ^ 400∣evalContact (evalZContact (combine F H u) z) P:=by
  rw[←apply_eq,combine,additional,map_add,map_mul,map_mul,map_pow,map_pow,apply_H]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (div_apply z P F H s div van) _) _)
 obtain ⟨Q,hQ⟩:=hd
 have vanish:Q=0:=by
  by_contra qn
  have w:=natDegree_evalContact_le 1048575 (W+400*H.natDegree) (by decide)
    _ P pd (B6402WitnessRootLoad.specialize_degree _ _ _ wt z)
  rw[hQ,natDegree_mul (pow_ne_zero _ hn') qn,natDegree_pow,deg] at w
  apply qn
  apply B6407MixedRegular.zero_of_root_orders x Q n _ (by omega)
  intro i
  have ri:=rts i
  rw[hQ] at ri
  have cp:IsCoprime (X-C (x i)) (H.map (evalRingHom z)):=
   (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (fun d=>holes i (dvd_iff_isRoot.mp d))
  exact cp.pow_left.pow_right.dvd_of_dvd_mul_left ri
 rw[hQ,vanish,mul_zero]

def gridSpace [CharP K 2] (x:I↪K) (size:Fintype.card I=2097152)
 (F:CP) (H:K[X][X]) (hn:H≠0) (grid:∀i,H.eval (C (x i))≠0)
 (cap:∀i,(H.coeff i).natDegree≤42*q) (div:C H∣F.coeff 1) (s:F.natDegree=1)
 (hf:Irreducible F) (inv:contactDeriv F=0) (irr:Irreducible (liftCRat F))
 (hw:5179*1048575≤W) (ht:21979*q≤T)
 (h:wdeg 1048575 F≤5660000) (g:mixed q F≤42*q) (t:totalDegree F≤5):
 GridSpace72 x F (Slots H.natDegree q T) 1048575 W (W+400*H.natDegree) 912 q (T-16800*q) T 5179 where
 lift:=lift72 F H W q T
 proper u hu:=by
  rw[lift_eq F H u hw ht h g t cap]
  exact proper F H hn hf s inv irr div u hu
 reduce u:=by
  rw[lift_eq F H u hw ht h g t cap]
  exact reduce72 x size F H hn grid cap div s u (limits F H u hw ht h g t cap).weight

end
end ProximityPrize.SubmissionBinaryLower.Grid72
