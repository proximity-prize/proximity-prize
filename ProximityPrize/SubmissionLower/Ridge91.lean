import ProximityPrize.SubmissionLower.Tail99Block
import ProximityPrize.SubmissionLower.Solve12Profile
import ProximityPrize.SubmissionLower.Critical01
import ProximityPrize.SubmissionLower.Pressure88

/-! Charge the exceptional retained factors directly on their incident
branches with a companion at the attained delay. The revised mixed
weight is needed only for these few shapes. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 22000

namespace Koala6979.Solve12
noncomputable section
open Finset Join03
open P1 (K)
open K1_13 (Shape InBox Row extend Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Koala6977.HigherDetect (sym_iff)
open Proof07 (Eligible dot)
open Part41 (bank ch clip residual chart mass through mem_through)
open Pass86
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

variable {w:Word} {Γ:Finset K} {s:Messages} {hm:Part19.Messages6979 w Γ s}
  {H:Head w} {f:Jets}

def both91 (x:Shape) : ℕ := min (min (dot floorV x) (floorX*x.b+floorL*x.j)) (dot tilted x)

open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore (mem_box4Submodule_iff)

theorem standard96 (full : H.Full) (hi : Irreducible f)
    (ht : 0 < (shape4 f).t) (hnot : ¬ f ∣ H.product)
    (safe : Crit01.live91 (shape4 f) → 8 ≤ ν H.product ∨ 15 ≤ delay w f)
    {v : ℕ} (hv : v ≤ ν H.product) :
    Proof08.certifiedDelay (shape4 f).b (shape4 f).j v ≤ delay w f := by
  letI : ContactRegime87:=⟨0⟩
  have he : Proof08.ByDelay (Part21.U w) H.product 14 :=
    fun i _ hx => H.early.span i hx
  have hd:Proof08.ByDelay (Part21.U w) f (delay w f):=
    fun i _ hx => (delay_spec w f).span i hx
  have hl:Proof08.floor85 (shape4 f).j ≤ delay w f:=by
    by_cases h:Crit01.live91 (shape4 f)
    · apply le_trans (b:=15) (by unfold Proof08.floor85; split <;> decide)
      rcases safe h with prior|good
      swap; exact good
      apply H.delay_test hi hnot prior
      unfold ν
      rcases h with ⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩|⟨hb,hj⟩ <;> rw [hb,hj] <;> decide
    have low:gate91 (shape4 f) < delay w f:=lt_of_not_ge (fun hh=>hnot (full f hi ht hh))
    unfold Crit01.live91 at h
    unfold Proof08.floor85
    unfold gate91 at low
    simp only [not_or] at h
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩:=h
    rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6,ite_eq_right h7,ite_eq_right h8,ite_eq_right h9,ite_eq_right h10,ite_eq_right h11,ite_eq_right h12,ite_eq_right h13,ite_eq_right h14,ite_eq_right h15] at low
    split_ifs at low ⊢ <;> omega
  exact max_le (Proof08.base_of_rows (Crit01.row_source w) hi.ne_zero (Proof08.positive_weight ht) H.ne he
    (hi.isRelPrime_iff_not_dvd.mpr hnot) hd (le_trans (by unfold Proof08.floor85; split <;> decide) hl) hv)
    (max_le (Proof08.corner_of_rows (Crit01.row_source w) hi.ne_zero ht hd) hl)

def order95 (x:Shape) := if 310≤x.b+5*x.j then 244 else if 5≤x.b ∧ x.b≤6 ∧ x.j=15 then 17 else if 35≤x.b ∧ x.b≤36 ∧ x.j=9 then 16 else if 20≤x.b ∧ x.b≤21 ∧ x.j=12 ∧ 4≤x.t then 16 else Proof08.certifiedDelay x.b x.j 0

def check95 (b j : ℕ) (u:ℕ) : Bool :=
  let x:Shape:=⟨b,j,u+1⟩
  decide (10 < order95 x ∧ Tight.fast (chart x) x ≤ (order95 x - 3)*both91 x)

def checks95 (b j:ℕ) := (List.range (j/3)).all (check95 b j)

private theorem row99_6: (Proof08.ridgeList99 6).all (fun b=>checks95 b 6)=true:=by decide +kernel
private theorem row99_9: (Proof08.ridgeList99 9).all (fun b=>checks95 b 9)=true:=by decide +kernel
private theorem row99_10: (Proof08.ridgeList99 10).all (fun b=>checks95 b 10)=true:=by decide +kernel
private theorem row99_11: (Proof08.ridgeList99 11).all (fun b=>checks95 b 11)=true:=by decide +kernel
private theorem row99_12: (Proof08.ridgeList99 12).all (fun b=>checks95 b 12)=true:=by decide +kernel
private theorem row99_15: (Proof08.ridgeList99 15).all (fun b=>checks95 b 15)=true:=by decide +kernel
private theorem row99_30: (Proof08.ridgeList99 30).all (fun b=>checks95 b 30)=true:=by decide +kernel
private theorem row99_33: (Proof08.ridgeList99 33).all (fun b=>checks95 b 33)=true:=by decide +kernel
private theorem row99_34: (Proof08.ridgeList99 34).all (fun b=>checks95 b 34)=true:=by decide +kernel
private theorem row99_35: (Proof08.ridgeList99 35).all (fun b=>checks95 b 35)=true:=by decide +kernel
private theorem row99_36: (Proof08.ridgeList99 36).all (fun b=>checks95 b 36)=true:=by decide +kernel
private theorem row99_37: (Proof08.ridgeList99 37).all (fun b=>checks95 b 37)=true:=by decide +kernel
private theorem row99_38: (Proof08.ridgeList99 38).all (fun b=>checks95 b 38)=true:=by decide +kernel
private theorem row99_39: (Proof08.ridgeList99 39).all (fun b=>checks95 b 39)=true:=by decide +kernel
private theorem row99_40: (Proof08.ridgeList99 40).all (fun b=>checks95 b 40)=true:=by decide +kernel
private theorem row99_41: (Proof08.ridgeList99 41).all (fun b=>checks95 b 41)=true:=by decide +kernel
private theorem row99_42: (Proof08.ridgeList99 42).all (fun b=>checks95 b 42)=true:=by decide +kernel
private theorem row99_43: (Proof08.ridgeList99 43).all (fun b=>checks95 b 43)=true:=by decide +kernel
private theorem row99_44: (Proof08.ridgeList99 44).all (fun b=>checks95 b 44)=true:=by decide +kernel
private theorem row99_45: (Proof08.ridgeList99 45).all (fun b=>checks95 b 45)=true:=by decide +kernel
private theorem row99_46: (Proof08.ridgeList99 46).all (fun b=>checks95 b 46)=true:=by decide +kernel
private theorem row99_47: (Proof08.ridgeList99 47).all (fun b=>checks95 b 47)=true:=by decide +kernel
private theorem row99_48: (Proof08.ridgeList99 48).all (fun b=>checks95 b 48)=true:=by decide +kernel
private theorem row99_49: (Proof08.ridgeList99 49).all (fun b=>checks95 b 49)=true:=by decide +kernel
private theorem row99_50: (Proof08.ridgeList99 50).all (fun b=>checks95 b 50)=true:=by decide +kernel
private theorem row99_51: (Proof08.ridgeList99 51).all (fun b=>checks95 b 51)=true:=by decide +kernel
private theorem row99_52: (Proof08.ridgeList99 52).all (fun b=>checks95 b 52)=true:=by decide +kernel
private theorem row99_53: (Proof08.ridgeList99 53).all (fun b=>checks95 b 53)=true:=by decide +kernel
private theorem row99_54: (Proof08.ridgeList99 54).all (fun b=>checks95 b 54)=true:=by decide +kernel
private theorem row99_55: (Proof08.ridgeList99 55).all (fun b=>checks95 b 55)=true:=by decide +kernel
private theorem row99_57: (Proof08.ridgeList99 57).all (fun b=>checks95 b 57)=true:=by decide +kernel
private theorem row99_60: (Proof08.ridgeList99 60).all (fun b=>checks95 b 60)=true:=by decide +kernel
private theorem row99_61: (Proof08.ridgeList99 61).all (fun b=>checks95 b 61)=true:=by decide +kernel
private theorem row99_62: (Proof08.ridgeList99 62).all (fun b=>checks95 b 62)=true:=by decide +kernel
private theorem row99_63: (Proof08.ridgeList99 63).all (fun b=>checks95 b 63)=true:=by decide +kernel
private theorem row99_64: (Proof08.ridgeList99 64).all (fun b=>checks95 b 64)=true:=by decide +kernel
private theorem row99_65: (Proof08.ridgeList99 65).all (fun b=>checks95 b 65)=true:=by decide +kernel

private theorem covered99 (j:ℕ) : (Proof08.ridgeList99 j).all (fun b=>checks95 b j)=true:=by
  by_cases h6:j=6
  · subst j;exact row99_6
  by_cases h9:j=9
  · subst j;exact row99_9
  by_cases h10:j=10
  · subst j;exact row99_10
  by_cases h11:j=11
  · subst j;exact row99_11
  by_cases h12:j=12
  · subst j;exact row99_12
  by_cases h15:j=15
  · subst j;exact row99_15
  by_cases h30:j=30
  · subst j;exact row99_30
  by_cases h33:j=33
  · subst j;exact row99_33
  by_cases h34:j=34
  · subst j;exact row99_34
  by_cases h35:j=35
  · subst j;exact row99_35
  by_cases h36:j=36
  · subst j;exact row99_36
  by_cases h37:j=37
  · subst j;exact row99_37
  by_cases h38:j=38
  · subst j;exact row99_38
  by_cases h39:j=39
  · subst j;exact row99_39
  by_cases h40:j=40
  · subst j;exact row99_40
  by_cases h41:j=41
  · subst j;exact row99_41
  by_cases h42:j=42
  · subst j;exact row99_42
  by_cases h43:j=43
  · subst j;exact row99_43
  by_cases h44:j=44
  · subst j;exact row99_44
  by_cases h45:j=45
  · subst j;exact row99_45
  by_cases h46:j=46
  · subst j;exact row99_46
  by_cases h47:j=47
  · subst j;exact row99_47
  by_cases h48:j=48
  · subst j;exact row99_48
  by_cases h49:j=49
  · subst j;exact row99_49
  by_cases h50:j=50
  · subst j;exact row99_50
  by_cases h51:j=51
  · subst j;exact row99_51
  by_cases h52:j=52
  · subst j;exact row99_52
  by_cases h53:j=53
  · subst j;exact row99_53
  by_cases h54:j=54
  · subst j;exact row99_54
  by_cases h55:j=55
  · subst j;exact row99_55
  by_cases h57:j=57
  · subst j;exact row99_57
  by_cases h60:j=60
  · subst j;exact row99_60
  by_cases h61:j=61
  · subst j;exact row99_61
  by_cases h62:j=62
  · subst j;exact row99_62
  by_cases h63:j=63
  · subst j;exact row99_63
  by_cases h64:j=64
  · subst j;exact row99_64
  by_cases h65:j=65
  · subst j;exact row99_65
  simp only [Proof08.ridgeList99,if_neg h6,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h15,if_neg h30,if_neg h33,if_neg h34,if_neg h35,if_neg h36,if_neg h37,if_neg h38,if_neg h39,if_neg h40,if_neg h41,if_neg h42,if_neg h43,if_neg h44,if_neg h45,if_neg h46,if_neg h47,if_neg h48,if_neg h49,if_neg h50,if_neg h51,if_neg h52,if_neg h53,if_neg h54,if_neg h55,if_neg h57,if_neg h60,if_neg h61,if_neg h62,if_neg h63,if_neg h64,if_neg h65]
  rfl

private theorem checked95 {b j:ℕ} (h:Proof08.ridge91 b j) : checks95 b j = true :=
  List.all_eq_true.mp (covered99 j) b h

theorem rates91 (x:Shape) (h:Proof08.ridge91 x.b x.j) (ht:0<x.t) (hl:3*x.t≤x.j) :
    10<order95 x ∧ Tight.fast (chart x) x ≤ (order95 x - 3)*both91 x := by
  rcases x with ⟨b,j,(_|u)⟩
  · exact False.elim (Nat.lt_irrefl _ ht)
  · change 3*(u+1)≤j at hl
    have hc:=List.all_eq_true.mp (checked95 h) u (List.mem_range.mpr (by change u<j/3; omega))
    exact of_decide_eq_true hc

theorem ridge_price91 (D:Proof07.Retained hm) (full:H.Full)
    (branches:∀ P∈D.T,Branch w P) (avoid:∀ P∈D.T,H.product ∉ P)
    (hf:Irreducible f) (ht:0<(shape4 f).t) (hp:(shape4 f).t<K1.p)
    (hb:(shape4 f).b<K1.p)
    (safe:Crit01.live91 (shape4 f) → 8 ≤ ν H.product ∨ 15 ≤ delay w f)
    (h:Proof08.ridge91 (shape4 f).b (shape4 f).j) :
    1920*mass D.data D.T f ≤ both91 (shape4 f):=by
  letI : ContactRegime87:=⟨0⟩
  obtain ⟨he,hprice⟩:=rates91 _ h ht (Proof07.index_range f).2
  rw [Tight.fast_eq] at hprice
  let e:=order95 (shape4 f)
  have ep:10<e:=he
  by_cases met:D.meets f
  case neg =>
    have zero:mass D.data D.T f=0:=by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [D.data.outside i hi f (fun h => met ⟨i,hi,h⟩),zero_mul]
    rw [zero,mul_zero]
    exact Nat.zero_le _
  obtain ⟨P,hP,hmem⟩:=met
  obtain ⟨q,hq,hcop,box,hr⟩:∃ q:Jets,q≠0 ∧ IsRelPrime f q ∧
        InBox (shape4 q) bank ∧ Part41.OnAll D.data (e-3) q:=by
    by_cases heavy:310≤(shape4 f).b+5*(shape4 f).j
    · have hfixed:e=244:=if_pos heavy
      rw [hfixed]
      letI : Infinite GenericField := Infinite.of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
      have hl := Part41.losses_of_prime_cases D.data columns_down columns_box D.height
        (cases_on branches) (by decide : 332 < 766)
      obtain ⟨Q,hQ,hproper⟩ := Part41.escape_large_factor D.data (Part41.box_volume GenericField)
        columns_down columns_box columns_card (by unfold Part41.Certified; decide:Part41.Certified 310 241 332) hl
        (retained_supply (fun P => (D.bin P).card) branches) hf hb heavy
      exact ⟨Q, fun hzero=>hproper (hzero.symm ▸ dvd_zero _),hf.isRelPrime_iff_not_dvd.mpr hproper,
         mem_box4Submodule_iff.mp (Part41.layer_box D.data columns_box 241 hQ),
         ((Part41.mem_layer D.data).mp hQ).2⟩
    have hmiss:¬ f∣H.product:=fun d=>avoid P hP (P.mem_of_dvd d hmem)
    have hd:e≤delay w f:=by
      unfold e order95
      rw [if_neg heavy]
      split
      · rename_i h5
        by_contra! hsmall
        have d:Proof08.ByDelay (Part21.U w) f 16:=fun i _ hx =>
          (pow_dvd_pow _ (Nat.sub_le_sub_left (show delay w f ≤ 16 by omega) i)).trans ((delay_spec w f).span i hx)
        exact Proof08.clear95 (source w) hf.ne_zero d (fits95 w) h5.1 h5.2.2.ge ht _
          (by decide +kernel : Proof08.Clear95 5 15 16 944)
      split
      · rename_i h35
        by_contra! hsmall
        have d:Proof08.ByDelay (Part21.U w) f 15:=fun i _ hx =>
          (pow_dvd_pow _ (Nat.sub_le_sub_left (show delay w f ≤ 15 by omega) i)).trans ((delay_spec w f).span i hx)
        exact Proof08.clear95 (source w) hf.ne_zero d (fits95 w) h35.1 h35.2.2.ge ht _
          (by decide +kernel : Proof08.Clear95 35 9 15 1562)
      split
      · rename_i h20
        by_contra! hsmall
        have d:Proof08.ByDelay (Part21.U w) f 15:=fun i _ hx =>
          (pow_dvd_pow _ (Nat.sub_le_sub_left (show delay w f ≤ 15 by omega) i)).trans ((delay_spec w f).span i hx)
        exact Proof08.clear99 (source w) hf.ne_zero d (fits95 w) h20.1 h20.2.2.1.ge h20.2.2.2
      exact standard96 full hf ht hmiss safe (Nat.zero_le _)
    obtain ⟨W,l,a,hW,_,hl,hfa,hnext⟩:=attaining (by omega:0<e) hd
    have hw:=bank_box l (Part21.generator_mem hW)
    have ho:Part41.OnAll D.data (l-3) (Part21.generic W):=by
      intro Q hQ
      letI:Q.IsPrime:=(branches Q hQ).prime
      exact (sym_iff (P:=Q) (r:=l-3) (f:=Part21.generic W)).mpr
        ((branches Q hQ).retains l W hW)
    obtain ⟨q,hq,hcop,hb,hr⟩:=Part41.derivative_companion D.data (E:=1) (d:=0) hf ht hp hw
      (Part41.onAll_mono D.data ho (show e-3+a ≤ l-3 by omega)) hfa hnext isRelPrime_one_right
      (fun i hi=>(D.prime i hi).one_notMem) (by simp)
    have box:InBox (shape4 q) bank:=by simpa [Part41.residual,bank] using hb
    exact ⟨q,hq,hcop,box,hr⟩
  have hsub:through D.data f ⊆ D.T:=fun _ hi => ((mem_through D.data).mp hi).1
  have hc:Part41.CommonChart D.data (through D.data f) (chart (shape4 f)):=
    ⟨le_max_right _ _,ht,le_max_right _ _,f,hf,ht,hp,
      ⟨le_max_left _ _,le_max_left _ _,le_rfl⟩,fun _ hi => ((mem_through D.data).mp hi).2⟩
  have bill:= D.mixed91 Jet91.budget91 _ hsub _ hc f q hf.ne_zero hq hcop box
  apply Nat.le_of_mul_le_mul_left _ (show 0<e-3 by omega)
  refine le_trans ?_ (bill.trans hprice)
  change (e-3)*(1920*mass D.data D.data.T f) ≤ _
  rw [←Part41.mass_through D.data f,mul_left_comm]
  apply Nat.mul_le_mul_left
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi=>?_
  rw [←mul_assoc,mul_comm (e-3)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (D.data.order i (hsub hi) (e-3) q hq (hr i (hsub hi))))

end
end Koala6979.Solve12

