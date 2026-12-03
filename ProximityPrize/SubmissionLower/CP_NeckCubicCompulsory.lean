import ProximityPrize.SubmissionLower.CP_NeckQuadratic
import ProximityPrize.SubmissionLower.CP_Batch_CubicContactCompulsory_111bac0d9b445f7d

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Research6977.NeckCompulsoryWords
noncomputable section
open Polynomial Finset K1 K1_14 K1_14_1 LineBlocks LineRank LineSource LineContact AlternativeSource
open Lower6960
open scoped Polynomial Classical


/-- Integral ordinate pricing up to degree 63 on the actual 69.71 word. -/
theorem ordinate_price {w : I → K} {s : K → K[X]} {T : Finset K}
    (words : RetainedShortening.Word 179720 133503 w s T) (t : K → L) (inj : Function.Injective t)
    (Q : CurvatureSquares.Ordinate) (qn : Q ≠ 0) (n : ℕ) (lo : 3 ≤ n) (hi : n < 64)
    (deg : Q.natDegree ≤ n) (roots : ∀ z ∈ T, CurvatureSquares.ordEval (t z) (liftPoly (s z)) Q = 0) :
    T.card ≤ (Checkpoint.DirectionalPrice.rate n + (2*n-1)) * (CurvatureSquares.zView Q).natDegree + (n-1)*Q.natDegree := by
  apply LineTariff.priceOfMarked t inj Q qn n lo (hi.trans (by decide)) deg roots
  intro U sub H ir degree marks
  let W : RetainedShortening.Word 179720 133503 w s U :=
    ⟨words.distinct.mono sub, fun z hz => words.degree z (sub hz), fun z hz => words.hits z (sub hz)⟩
  exact Checkpoint.EarlyJoinMarked.factor W t inj ir n lo hi degree marks

abbrev sites:ℕ:=54000
abbrev tagWidth:ℕ:=489689093181
abbrev exceptions:ℕ:=226+p*20
abbrev charge:ℕ:=17397674102538474+sites*exceptions
private abbrev φ:=algebraMap K L
private def order (D:Finset I) (i:I):ℕ:=if i∈D then 63 else 38
private abbrev widths (r h e:ℕ) (j:Fin 64):ℕ:=38*179720+25*r+2*e*63-(131071+h)*j.val
private abbrev Source (r h e:ℕ):=Coeffs L 63 tagWidth (widths r h e)
private abbrev Input (r h e:ℕ):=Source r h e × ((i:Fin 2)→Layers L 63 tagWidth e (weight i))
private abbrev Code (D:Finset I):=(i:I)→(b:Fin (order D i))→Fin (tagWidth+1)→Fin (order D i-b.val)→L
private abbrev PoleRows (e:ℕ):=Fin 2→Fin 64→Fin (tagWidth+1)→Fin (e*63)→L
private abbrev Output (D:Finset I) (e:ℕ):=Code D × PoleRows e

private def conditions {h e:ℕ} (D:Finset I) (w:I→L) (bs:(i:Fin 2)→WeightedPole L e (weight i)):
    Input D.card h e →ₗ[L] Output D e where
  toFun v:=(fun i b t a=>observe (shift (w i) (row v.1)) ((Polynomial.X-C (nodeL i))^(order D i-b.val)) b.val t.val a.val,
    fun i y t a=>observe (row v.1-blockSum (bs i).E (bs i).eqn (v.2 i)) ((bs i).E^63) y t a)
  map_add' v w':=by
    apply Prod.ext
    · funext i b t a;simp only [Prod.fst_add,row_add,map_add,observe_add];rfl
    · funext i y t a;simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,row_add,block_add,observe_sub,observe_add];abel
  map_smul' s v:=by
    apply Prod.ext
    · funext i b t a;simp only [Prod.smul_fst,row_smul,map_smul,observe_smul];rfl
    · funext i y t a;simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,row_smul,block_smul,observe_sub,observe_smul,smul_sub];rfl

private theorem code_dim (D:Finset I) (size:D.card=sites):
    Module.finrank L (Code D)=((262144-sites)*741+sites*2016)*(tagWidth+1):=by
  simp only [Code,Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
  have inner (i:I):(∑ j:Fin (order D i),(tagWidth+1)*(order D i-j.val))=(tagWidth+1)*(if i∈D then 2016 else 741):=by
    rw [←mul_sum];congr 1;by_cases yes:i∈D
    · rw [show order D i=63 from ite_eq_left yes,ite_eq_left yes];exact (by decide +kernel : (∑ j:Fin 63,(63-j.val))=2016)
    · rw [show order D i=38 from ite_eq_right yes,ite_eq_right yes];exact (by decide +kernel : (∑ j:Fin 38,(38-j.val))=741)
  simp_rw [inner];rw [←mul_sum,sum_ite]
  simp only [sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ D),card_univ,Fintype.card_fin,size]
  norm_num [sites,tagWidth]

private theorem rank (D:Finset I) (size:D.card=sites) (h e:ℕ) (lo:2329≤h) (en:h≤e):
    Module.finrank L (Output D e)<Module.finrank L (Input D.card h e):=by
  have c:=code_dim D size
  have aux (i:Fin 2):(∑ j:Fin 63,(j.val+1)*((tagWidth-(63-j.val)*weight i+1)*e))=
      (if i=0 then 987213211811232 else 894143954861472)*e:=by
    simp_rw [←Nat.mul_assoc,←sum_mul];apply congrArg (·*e)
    fin_cases i <;> norm_num [Fin.sum_univ_succ, weight, tagWidth]
  let W:=38*179720+25*D.card+2*e*63
  have balance:64*W≤(∑ j:Fin 64,widths D.card h e j)+(131071+h)*2016:=by
    have sumj:(∑ j:Fin 64,j.val)=2016:=by decide +kernel
    rw [←sumj,mul_sum,←sum_add_distrib]
    calc _=∑ _j:Fin 64,W:=by simp
         _≤_:=sum_le_sum (fun i _=>by dsimp [widths,W];omega)
  have form:Module.finrank L (Input D.card h e)=(∑ j:Fin 64,widths D.card h e j)*(tagWidth+1)+
      (987213211811232+894143954861472)*e:=by
    simp only [Input,Source,Coeffs,Layers,Box,Module.finrank_prod,Module.finrank_pi_fintype,dimLT,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,aux,Fin.sum_univ_two]
    rw [←mul_sum,Nat.mul_comm (tagWidth+1),Nat.add_mul];rfl
  rw [form];simp only [Output,Module.finrank_prod,c,PoleRows,Module.finrank_pi_fintype,Module.finrank_self,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one]
  dsimp [W] at balance;rw [size] at balance ⊢;unfold sites tagWidth at *;omega

private theorem source (D:Finset I) (size:D.card=sites) (h e:ℕ) (lo:2329≤h) (en:h≤e) (w:I→L)
    (bs:(i:Fin 2)→WeightedPole L e (weight i)):
    ∃ v:Input D.card h e,row v.1≠0 ∧ conditions D w bs v=0:=by
  let f:=conditions (h:=h) D w bs
  have ker:LinearMap.ker f≠⊥:=fun eq=>(rank D size h e lo en).not_ge
    (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq))
  obtain ⟨v,vm,vn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot ker
  have van:f v=0:=vm
  refine ⟨v,?_,van⟩;intro z
  have rest (i:Fin 2):v.2 i=0:=by
    apply residue_zero (show 63*weight i≤tagWidth by fin_cases i <;> decide) (bs i).E (bs i).eqn (bs i).monic (bs i).degree (bs i).regular
    funext y t a
    have eq:=congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd van) i) y) t) a
    change observe (row v.1-blockSum _ _ (v.2 i)) ((bs i).E^63) _ _ _=0 at eq
    simpa [z,observe,residue,Polynomial.neg_modByMonic] using eq
  exact vn (Prod.ext (row_zero _ z) (funext rest))

/-- Shared received coordinates, with a separate small exceptional set
at each coordinate, suffice on the entire family. -/
theorem count {top u del Γ} (M:P1.ModelAt top u del) (F:P1.FamilyAt 179720 M Γ)
    (T:Finset K) (sub:T⊆Γ) (lo:2329≤M.overhead) (hi:M.overhead≤2333)
    (D:Finset I) (size:D.card=sites)
    {v : ℕ} (rare:∀ i∈D,(T.filter fun z=>(F.scalar z).eval (node i)≠M.word i).card≤v):
    T.card≤17397674102538474+sites*v:=by
  let bad:=D.biUnion fun i=>T.filter fun z=>(F.scalar z).eval (node i)≠M.word i
  let V:=T\bad
  have bs:bad⊆T:=by intro z hz;obtain ⟨i,_,hz⟩:=mem_biUnion.mp hz;exact (mem_filter.mp hz).1
  have vs:V⊆T:=sdiff_subset
  have fee:bad.card≤sites*v:=(card_biUnion_le).trans ((sum_le_sum rare).trans (by rw [sum_const,nsmul_eq_mul,size];rfl))
  have hit {z:K} (hz:z∈V) {i:I} (hi:i∈D):(F.scalar z).eval (node i)=M.word i:=by
    by_contra no;exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨vs hz,no⟩⟩)
  obtain ⟨P,pn,py,pw,roots⟩:=NeckMixedContact.ordinate_of_row M F V (vs.trans sub) (by omega) D 38 25 63 tagWidth (by
    intro blocks
    obtain ⟨v,live,van⟩:=source D size M.overhead.toNat M.E.natDegree (by omega) (by unfold P1.ModelAt.overhead;omega) (fun i=>φ (M.word i)) blocks
    refine ⟨v.1,live,?_,?_⟩
    · intro z hz i
      let U:=(F.mark z (sub (vs hz))).bad.support
      have one (yes:(F.scalar z).eval (node i)=M.word i):(Polynomial.X-C (nodeL i))^(order D i)∣
          sample (φ (M.label z)) (liftPoly (F.scalar z)) (row v.1):=by
        apply node_read _ (φ (M.word i)) v.1 _ _ _ ((Polynomial.eval_map_apply φ _).trans (congrArg φ yes))
        intro y t a;exact congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst van) i) y) t) a
      change (Polynomial.X-C (nodeL i))^((if i∈U then 38 else 0)+(if i∈D then 25 else 0))∣_
      by_cases di:i∈D
      · apply Dvd.dvd.trans _ (one (hit hz di));apply pow_dvd_pow
        rw [show order D i=63 from ite_eq_left di,ite_eq_left di];split <;> decide
      · by_cases ui:i∈U
        · simp only [ite_eq_left ui,ite_eq_right di,Nat.add_zero]
          simpa only [order,ite_eq_right di] using one ((F.mark z (sub (vs hz))).scalar_hits i ui)
        · simp [ui,di]
    · intro i t S pole;apply block_read (blocks i) v.1 (v.2 i) (by fin_cases i <;> decide) _ t S pole
      intro y j a;exact congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd van) i) y) j) a)
  let tag (z:K):=φ (M.label z)
  have inj:Function.Injective tag:=fun _ _ eq=>sub_left_inj.mp (φ.injective eq)
  have words:RetainedShortening.Word 179720 133503 M.word F.scalar V:=
    ⟨F.distinct.mono (vs.trans sub),fun z hz=>Research6975.PoleHeight.scalar_degree_at M F 2432 (by omega) (sub (vs hz)),
      fun z hz=>let m:=F.mark z (sub (vs hz));⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩⟩
  have price:=ordinate_price words tag inj P pn 63 (by decide) (by decide) py roots
  have bill:V.card≤17397674102538474:=price.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ pw) (Nat.mul_le_mul_left _ py)).trans (by decide +kernel))
  have split:=card_sdiff_add_card_eq_card bs;change V.card+bad.card=T.card at split
  omega

#print axioms count
end
end Research6977.NeckCompulsoryWords
