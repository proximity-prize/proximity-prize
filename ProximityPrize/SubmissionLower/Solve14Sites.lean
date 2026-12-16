import ProximityPrize.SubmissionLower.Solve14Slope

/-!
# Proper site cuts on the graph

The observation map in Part11 is specialized here to the low degree
bound, the original scalar map and an arbitrary subset of its labels.
Each common hit supplies one evaluation, leaving a Taylor prefix of
length 133473 minus the number of common hits.
The physical derivative numerators are divided by their factorials and
padded to one common denominator for the Taylor functional.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset MvPolynomial
open ProximityPrize.Benchmark
open scoped Classical
open P1 (I K node)
open K1_13 (Geom Row extend embed atJet)
open K1_13_6 (GenericField)
open Koala6978.Jet4 (jetPoint5 polyToGeneric polyToGeneric_injective
  evalGeneric5 evalGeneric5_toGenericField5)
open Koala6978.Jet4.AlgGeo (separant5 totalDeriv)
open Part23 (five graphDirection)
open Proof04 (chartSlices rowMap deg idx)
open Part19 (Messages6979 commonHits)
variable {w:I → K} {s:Scalar} {Δ Γ:Labels} {g:Row 4}

section Interpolation
variable {F:Type} [Field F]
def observations (ι:K →+* F) (t:F) (U:Finset I) :
    Polynomial.degreeLT F 133473 →ₗ[F] ((Fin (133473-U.card) → F) × (U → F)):=
  LinearMap.prod
    (LinearMap.pi fun j:Fin (133473-U.card) =>
      (Polynomial.lcoeff F j.val).comp
        ((Polynomial.taylor t).comp (Polynomial.degreeLT F 133473).subtype))
    (FrobeniusLocator.Strata.boundedEvaluation (fun i:U => ι (node i.val)) 133473)

theorem observations_ker (ι:K →+* F) (t:F) (ht: ∀ i,ι (node i) ≠ t)
    (U:Finset I): (observations ι t U).ker = ⊥ :=by
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  apply Subtype.ext
  change p.val = 0
  by_contra hne
  have hdeg:= (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
    (Polynomial.mem_degreeLT.mp p.property)
  have hdvd:Polynomial.X^(133473-U.card) ∣ Polynomial.taylor t p.val:=by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro j hj
    exact congrFun (congrArg Prod.fst hp) ⟨j,hj⟩
  obtain ⟨q,hq⟩:=hdvd
  have hq0:q ≠ 0:=by
    intro h
    apply hne
    apply Polynomial.taylor_injective t
    rw [hq,h,mul_zero,map_zero]
  have hcount:U.card ≤ q.natDegree:=by
    refine FrobeniusLocator.Strata.root_nodes_card_le (fun i => ι (node i)-t)
      (fun _ _ he => IRSProfile.domain.injective (ι.injective (sub_left_inj.mp he))) q hq0 U ?_
    intro i hi
    have heval:p.val.eval (ι (node i)) = 0:=
      congrFun (congrArg Prod.snd hp) ⟨i,hi⟩
    rw [← Polynomial.taylor_eval_sub t,hq,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X] at heval
    exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (ht i)))
  have he:=Polynomial.natDegree_taylor p.val t
  rw [hq,Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
    Polynomial.natDegree_X_pow] at he
  omega

theorem site_functional (ι:K →+* F) (t:F) (ht: ∀ i,ι (node i) ≠ t)
    (hs:Messages6979 w Δ s) (i:I) :
    ∃ c:F,∃ a:Fin (133473-(commonHits w Δ s).card) → F,
      ∀ z ∈ Δ,c + ∑ j,a j * (Polynomial.taylor t ((s z).map ι)).coeff j.val =
        ι ((s z).eval (node i)) - ι (w i):=by
  let U:=commonHits w Δ s
  let L:=133473 - U.card
  obtain ⟨back,hback⟩:= (observations ι t U).exists_leftInverse_of_injective
    (observations_ker ι t ht U)
  let ev: ((Fin L → F) × (U → F)) →ₗ[F] F:=
    (Polynomial.leval (ι (node i))).comp ((Polynomial.degreeLT F 133473).subtype.comp back)
  let given (u:U):=ι (w u.val)
  let vec (j:Fin L): ((Fin L → F) × (U → F)):= (Pi.single j 1,0)
  refine ⟨ev (0,given) - ι (w i),fun j => ev (vec j),?_⟩
  intro z hz
  let f:=s z
  have hd : f.natDegree ≤ 133472 := (hs.degree z hz).trans (by decide)
  have hlt:f.natDegree < 133473:=Nat.lt_succ_of_le hd
  have hdeg:f.degree < 133473:=Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hlt)
  let p:Polynomial.degreeLT F 133473:=
    ⟨f.map ι,Polynomial.mem_degreeLT.mpr (Polynomial.degree_map_le.trans_lt hdeg)⟩
  let entry (j:Fin L):= (Polynomial.taylor t (f.map ι)).coeff j.val
  have heq:observations ι t U p =
      (0,given) + ∑ j:Fin L,entry j • vec j:=by
    apply Prod.ext
    · funext j
      change entry j = ((0,given) + ∑ j:Fin L,entry j • vec j).1 j
      simp [vec,Prod.fst_sum,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
    · funext v
      change (f.map ι).eval (ι (node v.val)) =
        ((0,given) + ∑ j:Fin L,entry j • vec j).2 v
      have hcommon:f.eval (node v.val) = w v.val:=
        (mem_filter.mp (show v.val ∈ commonHits w Δ s from v.property)).2 z hz
      simp [vec,Prod.snd_sum,given,Polynomial.eval_map_apply,hcommon]
  have hv:ev (observations ι t U p) = ι (f.eval (node i)):=by
    have hinv:back (observations ι t U p) = p:=LinearMap.congr_fun hback p
    change (back (observations ι t U p)).val.eval (ι (node i)) = _
    rw [hinv]
    exact Polynomial.eval_map_apply ι (node i) (p:=f)
  rw [heq,map_add,map_sum] at hv
  have he: (∑ j:Fin L,ev (vec j) * entry j) =
      ∑ j:Fin L,ev (entry j • vec j):=by
    exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]
  change ev (0,given) - ι (w i) + (∑ j:Fin L,ev (vec j) * entry j) =
    ι (f.eval (node i)) - ι (w i)
  rw [he,← hv]
  ring

def constMap:K →+* GenericField:= (polyToGeneric.comp Polynomial.C).comp embed
def centre:=polyToGeneric Polynomial.X

theorem away (i:I):constMap (node i) ≠ centre:=by
  intro he
  exact Polynomial.X_sub_C_ne_zero (embed (node i)) (sub_eq_zero.mpr
    (polyToGeneric_injective he.symm))

theorem taylor_physical (f:Polynomial K) (i:ℕ) :
    (Polynomial.taylor centre (f.map constMap)).coeff i =
      polyToGeneric (Polynomial.hasseDeriv i (extend f)):=by
  rw [constMap,← Polynomial.map_map,Polynomial.taylor_coeff,Polynomial.hasseDeriv_map,
    Polynomial.eval_map]
  simpa only [centre,Polynomial.eval₂_C_X,extend] using
    (Polynomial.hom_eval₂ (Polynomial.hasseDeriv i (extend f)) Polynomial.C
      polyToGeneric Polynomial.X).symm

end Interpolation

section Reads
local instance:CharP Geom K1.p:=charP_of_injective_ringHom K1_13.embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

theorem factorial_unit {i:ℕ} (hi:i < 133500): (i.factorial:GenericField) ≠ 0:=by
  intro h
  have hp:Nat.Prime K1.p:= (CharP.char_is_prime_or_zero K1.K K1.p).resolve_right (by decide)
  have hd:= (CharP.cast_eq_zero_iff GenericField K1.p i.factorial).mp h
  exact (hi.trans (by decide:133500 < K1.p)).not_ge (hp.dvd_factorial.mp hd)

theorem sep_fits {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j) (h:FlowFit g b j) :
    openCoord g ∈ (chartSlices GenericField hb hj).space 1:=by
  have he:openCoord g = pderiv 4 (derived g):=by
    change rowMap (Koala6978.Jet4.AlgGeo.liftRow (Proof04.slope g)) = _
    rw [← last_flow]
    simp only [derived,separant5,rowMap,pderiv_map]
  rw [he]
  apply five.mem_box.mpr
  intro i
  rw [one_smul]
  refine (weightedTotalDegree_pderiv_le_sub (five.wt i) 4 (derived g)).trans
    ((Nat.sub_le_sub_right (five.mem_box.mp h i) _).trans ?_)
  change Part23.graphCap b j i - five.wt i 4 ≤ graphDirection b j i
  fin_cases i
  · exact le_rfl
  · change j+1-4 ≤ j-2
    omega
  · exact Nat.sub_le 1 1

variable {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)

theorem coordinate_mem {i:Fin 5} {l:ℕ} (pos:1 ≤ l) (hi:i.val ≤ l) :
    MvPolynomial.X i ∈ (chartSlices GenericField hb hj).space l:=by
  apply five.mem_box.mpr
  intro t
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply X_mem_restrictWeightedDegree
  rw [Pi.smul_apply,nsmul_eq_mul]
  have hv:=Part23.graphDirection_pos hb hj t
  refine le_trans ?_ (Nat.le_mul_of_pos_right l hv)
  fin_cases t
  · exact pos
  · exact hi
  · change (Pi.single (4:Fin 5) 1:Fin 5 → ℕ) i ≤ l
    rw [Pi.single_apply]
    split <;> omega

theorem mul_mem_chart {l m:ℕ} {x y:Five}
    (hx:x ∈ (chartSlices GenericField hb hj).space l)
    (hy:y ∈ (chartSlices GenericField hb hj).space m) :
    x*y ∈ (chartSlices GenericField hb hj).space (l+m):=by
  change x*y ∈ five.box GenericField ((l+m) • graphDirection b j)
  rw [add_smul]
  exact five.mul_box hx hy

theorem pow_mem_chart {x:Five}
    (hx:x ∈ (chartSlices GenericField hb hj).space 1) (n:ℕ) :
    x^n ∈ (chartSlices GenericField hb hj).space n:=by
  change x ∈ five.box GenericField (1 • graphDirection b j) at hx
  rw [one_smul] at hx
  exact five.pow_box hx n

def value (s:Scalar) (a:K):=evalGeneric5 (extend (s a))

theorem read_one (F:Row 4) (s:Scalar) (a:K)
    (hf:atJet F (extend (s a)) = 0) (n:ℕ) :
    value s a (rowMap (num (totalDeriv F) n)) =
      value s a (openCoord F)^n * (((n+4).factorial:GenericField) *
        polyToGeneric (Polynomial.hasseDeriv (n+4) (extend (s a)))):=by
  let S:=extend (s a)
  have hscale:Polynomial.derivative^[n+4] S = ((n+4).factorial:Polynomial Geom) *
      Polynomial.hasseDeriv (n+4) S:=by
    have hs:=congrFun (Polynomial.factorial_smul_hasseDeriv (R:=Geom) (n+4)) S
    rw [← hs,LinearMap.smul_apply,nsmul_eq_mul]
  have ev (p:Row 5):value s a (rowMap p) = polyToGeneric (atJet p S):=
    evalGeneric5_toGenericField5 p S
  rw [ev,eval_num F S hf,hscale,last_flow,openCoord,lifted,ev,map_mul,map_pow,map_mul,map_natCast]

theorem read_entry (hb:2 ≤ b) (hj:3 ≤ j) (fit:FlowFit g b j)
    {l:ℕ} (hl:l ≤ 133500) (i:Fin l)
    (row: ∀ a ∈ Δ,atJet g (extend (s a)) = 0) :
    ∃ y ∈ (chartSlices GenericField hb hj).space l,∀ a ∈ Δ,
      value s a y = value s a (openCoord g ^ (l-4)) *
        (Polynomial.taylor centre ((s a).map constMap)).coeff i.val:=by
  let V:=chartSlices GenericField hb hj
  let d:=openCoord g
  have hd:d ∈ V.space 1:=sep_fits hb hj fit
  by_cases hi:i.val < 4
  · let k:Fin 5:= ⟨i.val,by omega⟩
    let m:=min l 4
    have hk:MvPolynomial.X k ∈ V.space m:=
      coordinate_mem hb hj (by unfold m; omega) (by change i.val ≤ min l 4; omega)
    have hprod:=mul_mem_chart hb hj (pow_mem_chart hb hj hd (l-4)) hk
    rw [show l-4+m = l by unfold m; omega] at hprod
    refine ⟨_,hprod,fun a _ => ?_⟩
    rw [map_mul,taylor_physical]
    have hx:value s a (MvPolynomial.X k) = jetPoint5 (extend (s a)) k:=
      MvPolynomial.eval_X k
    exact congrArg (fun y => value s a (d^(l-4))*y) hx
  obtain ⟨n,hn⟩: ∃ n,i.val = n+4:= ⟨i.val-4,by omega⟩
  let t:=num (totalDeriv g) n
  let c:GenericField:= ((n+4).factorial:GenericField)⁻¹
  have hprod:=mul_mem_chart hb hj (pow_mem_chart hb hj hd (l-i.val)) (num_fits hb hj fit n)
  rw [show l-i.val+(n+4) = l by omega] at hprod
  have hc:C c ∈ V.space 0:=by
    apply five.mem_box.mpr
    intro k
    change weightedTotalDegree _ (C c:Five) ≤ _
    rw [weightedTotalDegree_C]
    exact Nat.zero_le _
  have hmem:=mul_mem_chart hb hj hc hprod
  rw [zero_add] at hmem
  refine ⟨_,hmem,fun a ha => ?_⟩
  have he:value s a (C c) = c:=MvPolynomial.eval_C c
  have hu: ((n+4).factorial:GenericField) ≠ 0:=factorial_unit (by omega)
  rw [map_mul,he,map_mul,read_one g s a (row a ha),taylor_physical,hn,map_pow,map_pow]
  change c * (value s a d ^ (l-(n+4)) * (value s a d ^ n *
    (((n+4).factorial:GenericField) * _))) = value s a d ^ (l-4) * _
  rw [show l-4 = l-(n+4)+n by omega,pow_add]
  unfold c
  field_simp <;> ring

private theorem read_sum {l:ℕ} (φ:Five →+* GenericField) (D:Five)
    (num:Fin l → Five) (c:GenericField) (a u:Fin l → GenericField)
    (hC: ∀ b,φ (C b) = b) (hu: ∀ j,φ (num j) = φ D * u j) :
    φ (C c * D + ∑ j,C (a j) * num j) = φ D * (c + ∑ j,a j * u j):=by
  rw [map_add,map_sum,map_mul,hC,mul_add,Finset.mul_sum]
  refine congrArg₂ (fun s t:GenericField => s+t) (mul_comm _ _) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  change φ (C (a j) * num j) = φ D * (a j * u j)
  rw [map_mul,hC,hu,mul_left_comm]

private theorem siteAux (hb:2 ≤ b) (hj:3 ≤ j) (fit:FlowFit g b j)
    (row: ∀ a ∈ Δ,atJet g (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,openCoord g ∉ point s a) (i:I) (l:ℕ) (hl:l ≤ 133500)
    (c:GenericField) (a:Fin l → GenericField)
    (ha: ∀ z ∈ Δ,c + ∑ j,a j * (Polynomial.taylor centre ((s z).map constMap)).coeff j.val =
      constMap ((s z).eval (node i)) - constMap (w i)) :
    ∃ x ∈ (chartSlices GenericField hb hj).space l,∀ a ∈ Δ,
      x ∈ point s a ↔ (s a).eval (node i) = w i:=by
  let V:=chartSlices GenericField hb hj
  let D:=openCoord g ^ (l-4)
  have hD:D ∈ V.space l:=V.mono (Nat.sub_le l 4) (pow_mem_chart hb hj (sep_fits hb hj fit) (l-4))
  have hC (b:GenericField) (x:Five) (hx:x ∈ V.space l):C b * x ∈ V.space l:=by
    have hc:C b ∈ V.space 0:=by
      apply five.mem_box.mpr
      intro k
      change weightedTotalDegree _ (C b:Five) ≤ _
      rw [weightedTotalDegree_C]
      exact Nat.zero_le _
    simpa only [zero_add] using mul_mem_chart hb hj hc hx
  choose N hN heval using (fun j:Fin l => read_entry hb hj fit hl j row)
  refine ⟨C c*D + ∑ j,C (a j) * N j,(V.space l).add_mem (hC c _ hD)
    (Submodule.sum_mem (V.space l) (fun j _ => hC (a j) _ (hN j))),?_⟩
  intro z hz
  have hn:value s z D ≠ 0:=by
    rw [show D = openCoord g ^ (l-4) from rfl,map_pow]
    exact pow_ne_zero _ (fun h => reg z hz (RingHom.mem_ker.mpr h))
  have he:value s z (C c*D + ∑ j,C (a j)*N j) =
      value s z D * (constMap ((s z).eval (node i)) - constMap (w i)):=
    (read_sum (value s z) D N c a
      (fun j => (Polynomial.taylor centre ((s z).map constMap)).coeff j.val)
      (fun b => MvPolynomial.eval_C b) (fun j => heval j z hz)).trans
      (congrArg (fun y => value s z D * y) (ha z hz))
  change value s z (C c*D + ∑ j,C (a j)*N j) = 0 ↔ _
  rw [he,mul_eq_zero,or_iff_right hn,sub_eq_zero,constMap.injective.eq_iff]

theorem site (hm:Messages6979 w Δ s)
    (hb:2 ≤ b) (hj:3 ≤ j) (fit:FlowFit g b j)
    (row: ∀ a ∈ Δ,atJet g (extend (s a)) = 0)
    (reg: ∀ a ∈ Δ,openCoord g ∉ point s a) (many:1 < Δ.card) (i:I) :
    let l:=133473-(commonHits w Δ s).card
    ∃ x ∈ (chartSlices GenericField hb hj).space l,∀ a ∈ Δ,
      x ∈ point s a ↔ (s a).eval (node i) = w i:=by
  intro l
  obtain ⟨c,a,ha⟩:=site_functional constMap centre away hm i
  have hl:l ≤ 133473:=Nat.sub_le 133473 (commonHits w Δ s).card
  exact siteAux (s:=s) (w:=w) (Δ:=Δ) hb hj fit row reg i l
    (hl.trans (by decide:133473 ≤ 133500)) c a ha

end Reads
end
end Koala6979.Solve14
