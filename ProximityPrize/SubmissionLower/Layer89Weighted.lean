import ProximityPrize.SubmissionLower.Layer89Pair
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
theorem on_mem (act:Active I) (du:dual I) {n:ℕ} (hn:0<n)
    (h:orderOn I P n) : toJet P ∈ I := by
  simp only [orderOn,ite_eq_left du,sup_bot_eq] at h
  obtain ⟨a,ha,hs⟩:=h
  exact (act.prime.mem_or_mem ((Ideal.pow_le_self hn.ne' : I^n≤I) hs)).resolve_left ha


def Live (S:Finset (Ideal Ambient)) := ∀ I∈S, Active I ∧ dual I

def Paid (S:Finset (Ideal Ambient)) (t:Shape) (k:Fin 4) (q:ℕ) (f:Jet) : Prop :=
  ∀ a:Ideal Ambient → ℕ, (∀ I∈S,orderOn I f (a I)) →
    (∑ I∈S, q*a I*sectionDegree I k) ≤ pairCap (ownShape f) t k

theorem paid_of_cut (liv:Live S) (jt:t.J≤t.B) (ir:Irreducible f)
    (div:¬f∣Q) (ct:RowCaps Q t) (pq:0<q)
    (hQ:∀I∈S,toJet f ∈ I → orderOn I Q q) : Paid S t k q f := by
  intro a ha
  have cop:K1_14_3_2.ProperPair f Q:=by
    refine ⟨ir.ne_zero,fun h=>div (h ▸ dvd_zero _),?_⟩
    intro D d df dq
    exact div ((d.dvd_symm ir df).trans dq)
  let W:=S.filter fun I=>0<a I
  have restring : (∑ I∈S, q*a I*sectionDegree I k)=(∑ I∈W,q*a I*sectionDegree I k):=by
    unfold W
    rw [sum_filter]
    refine sum_congr rfl fun I _=>?_
    split <;>simp_all only [Nat.not_lt, Nat.le_zero, mul_zero,zero_mul]
  rw [restring]
  refine sections W k (fun I=>q*a I) (K1_14_2_2R.toJet_relPrime_of_properPair cop)
    (own_J_le_B ir.ne_zero) jt (own_caps f) ct (fun I h=>Nat.mul_pos pq (mem_filter.mp h).2) ?_
  intro I h
  obtain ⟨hi,pos⟩:=mem_filter.mp h
  obtain ⟨act,du⟩:=liv I hi
  refine ⟨act,fun _=>?_⟩
  have hin:=on_mem act du pos (ha I hi)
  rw [mul_comm]
  exact cross_loc act du (ha I hi) (hQ I hi hin)

open K1_14_2_2_4_3 (ordinaryIncl ordinary_contraction)
theorem paid_chain (liv:Live S) (comp:∀I∈S,chainCompatible P P I)
    (ir:Irreducible f) (dvd:f∣P) (z:f.natDegree=0) (sm:(ownShape f).B<K1.p)
    (hj:q≤t.J) (hb:(ownShape f).B*q≤t.B) (hu:(ownShape f).U*q≤t.U):
    Paid S t k q f:=by
  intro a ha
  by_cases pos:∃ I∈S,0<a I
  · obtain ⟨I,hi,pa⟩:=pos
    obtain ⟨act,du⟩:=liv I hi
    have h:=ha I hi
    let e:=f.coeff 0
    have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z).symm
    have ei:Irreducible e:=by
      have hc:Irreducible (C e:Jet):=eq.symm ▸ ir
      refine ⟨fun hh=>hc.not_isUnit (hh.map C),?_⟩
      intro x y he
      exact (hc.isUnit_or_isUnit (show C e=C x*C y by rw [he,map_mul])).imp isUnit_C.mp isUnit_C.mp
    have he:ordinaryIncl e ∈ I := by rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact on_mem act du pa h
    have ep:0<e.natDegree:=by
      have hmem:e∈I.comap ordinaryIncl:=he
      have hn:I.comap ordinaryIncl ≠ ⊥:=fun hz=>ei.ne_zero (by simpa [hz] using hmem)
      obtain ⟨g,_,gp,hg⟩:=ordinary_contraction act hn
      rw [hg,Ideal.mem_span_singleton] at hmem
      exact gp.trans_le (natDegree_le_of_dvd hmem ei.ne_zero)
    have be:(ownShape f).B=e.natDegree:=by
      rw [←eq];exact K1_14_2_2_2_1.jetDegree_C e
    have bd:0<(ownShape f).B:=be.symm ▸ ep
    have jz:(ownShape f).J=0:=z
    obtain ⟨g,u,clr,hpair,_⟩:=K1_14_3R.ordinary_graph e ei ep (be ▸ sm)
    let u1:Shape:={ownShape f with J:=1}
    have c1:RowCaps f u1:=by
      intro v y hy
      obtain ⟨hb,hj,hu⟩:=own_caps f v y hy
      exact ⟨hb,hj.trans (show (ownShape f).J≤1 by omega),hu⟩
    have ed:C e ∣ P:=eq.symm ▸ dvd
  
    have hq (L:Ideal Ambient) (hl:L∈S) (on:toJet f∈L) :
        orderOn L (K1_14_3R.chainCutter g) 1:=by
      have hx:=comp L hl e ei ep ed ed ((congrArg (fun u:Jet=> toJet u ∈ L) eq).mpr on) g u clr
      refine ⟨1,(liv L hl).1.prime.one_notMem,?_⟩
      rw [one_mul,pow_one]
      exact Ideal.mem_sup_left hx
    have ct:=K1_14_3R.chainCutter_caps_of_dvd ir.ne_zero c1 (by exact le_rfl) (dvd_of_eq eq) clr
    rw [eq] at hpair
    have lt:=paid_of_cut (k:=k) liv (show u1.J≤u1.B from bd) ir
      (hpair.no_common f ir (dvd_refl f)) ct (Nat.zero_lt_succ 0) hq a ha
    simp only [Nat.succ_eq_add_one,Nat.zero_add,one_mul] at lt
    simp only [mul_assoc,← Finset.mul_sum]
    apply (Nat.mul_le_mul_left q lt).trans
    have z':(ownShape f).J=0:=z
    clear lt
    fin_cases k <;> simp only [pairCap,u1,z',Nat.mul_zero,zero_mul,Nat.add_zero,zero_add,Nat.sub_zero,mul_one,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Fin.zero_eta,Fin.reduceFinMk]
    · simpa [mul_comm] using Nat.mul_le_mul_left (ownShape f).B hj
    · simpa [mul_comm] using Nat.mul_le_mul_left (ownShape f).U hj
    · exact (show q*((ownShape f).U*(ownShape f).B+(ownShape f).U*(ownShape f).B) ≤
          (ownShape f).U*_+_*(ownShape f).B from by
        exact (show q*((ownShape f).U*(ownShape f).B+(ownShape f).U*(ownShape f).B)=
          (ownShape f).U*((ownShape f).B*q)+((ownShape f).U*q)*(ownShape f).B by ring).trans_le
          (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_right _ hu)))
    · simpa [mul_left_comm,mul_comm,mul_assoc] using Nat.mul_le_mul_left (ownShape f).U hu
  · push Not at pos
    apply le_trans (le_of_eq ?_) (Nat.zero_le _)
    exact sum_eq_zero fun I hi=>by rw [Nat.eq_zero_of_le_zero (pos I hi),mul_zero,zero_mul]

end Layer89
end
