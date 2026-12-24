import ProximityPrize.SubmissionBinaryLower.JGrid53

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
namespace Recovery63
variable {F:Type} [Field F]
variable {S:Source F} {Hi Lo p:F[X]} {T V:ℕ}
private theorem packed (f:Frame S T V Hi Lo p)
  (de:S.e.natDegree≤192) (dp:p.natDegree≤192):
  Packed S 1 0 192 Hi∧Packed S 1 0 192 1:=by
 constructor
 ·refine ⟨here S.e*C Hi-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   refine max_le (natDegree_mul_le.trans ?_) ((here_deg _).trans dp)
   rw[natDegree_C,add_zero]
   exact (here_deg _).trans de
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  rw[map_sub,map_mul,see_here,see_here,see_eval,pow_zero,one_mul,pow_one]
  change S.e.eval₂ σ x*(Hi).eval₂ σ (x+y)=_
  rw[f.high R σ x y]
  linear_combination hJ
 refine ⟨here S.e,(here_deg _).trans de,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_one,mul_one,pow_one,pow_zero,one_mul,see_here]
private theorem narrow (f:Frame S T V Hi Lo p)
  (dh:Hi.natDegree=V) (hv:576<V) (lo:V+576<S.U.natDegree) {A B C₀ D:F[X]}
  (dA:A.natDegree≤576) (dB:B.natDegree≤576) (dC:C₀.natDegree≤576) (dD:D.natDegree≤576)
  (eq:(A*Hi+C₀)*S.U=(B*Hi+D)*S.e^S.ℓ):A=0∧B=0∧C₀=0∧D=0:=by
 have ex:S.e^S.ℓ∣A*Hi+C₀:= f.redU.symm.dvd_of_dvd_mul_right ⟨B*Hi+D,by rw[eq,mul_comm]⟩
 obtain ⟨W,hw⟩:=ex
 rw[mul_comm (S.e^S.ℓ)] at hw
 have hx:B*Hi+D=W*S.U:=by
  apply mul_right_cancel₀ (pow_ne_zero S.ℓ f.en)
  rw[←eq,hw]
  ring
 have nh:Hi≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 by_cases wn:W=0
 ·have low (a c:F[X]) (dc:c.natDegree≤576) (he:a*Hi+c=0):a=0∧c=0:=by
   by_cases az:a=0
   ·exact ⟨az,by simpa [az] using he⟩
   have dl:c.natDegree<(a*Hi).natDegree:=by rw[natDegree_mul az nh,dh];omega
   have d':=(natDegree_add_eq_left_of_natDegree_lt dl)
   rw[he,natDegree_zero,natDegree_mul az nh,dh] at d'
   omega
  rw[wn,zero_mul] at hw hx
  obtain ⟨a,c⟩:=low A C₀ dC hw
  obtain ⟨b,d⟩:=low B D dD hx
  exact ⟨a,b,c,d⟩
 have top:(B*Hi+D).natDegree≤V+576:=by
  apply (natDegree_add_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) ?_ <;> omega
 rw[hx,natDegree_mul wn f.un] at top
 omega
private theorem independent (f:Frame S T V Hi Lo p)
  (dh:Hi.natDegree=V) (hv:576<V) (lo:V+576<S.U.natDegree)
  (w:Bool × Bool × Fin (576+1) → F) (hn:w≠0):
  (∑ i,C (w i)*square Hi 1 S.U (S.e^S.ℓ) 576 i)≠0:=by
 let r (i j:Bool):=row (fun t => w (i,j,t))
 let g (i:Bool) := ∑ j,pick S.U (S.e^S.ℓ) j*r i j
 have eq:(∑ i,C (w i)*square Hi 1 S.U (S.e^S.ℓ) 576 i)=∑ i,pick Hi 1 i*g i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold square
  ring
 rw[eq]
 intro z
 simp only[g,Fintype.sum_bool,pick,ite_true,Bool.false_eq_true,ite_false] at z
 have rd (i j:Bool):(r i j).natDegree≤576:=row_deg _
 obtain ⟨a,b,c,d⟩:=narrow f dh hv lo (rd true true)
  (show (-(r true false)).natDegree≤576 by rw[natDegree_neg];exact rd _ _)
  (rd false true)
  (show (-(r false false)).natDegree≤576 by rw[natDegree_neg];exact rd _ _)
  (by linear_combination z)
 have zr:∀ i j,r i j=0:=by
  rintro (_|_) (_|_)
  ·exact neg_eq_zero.mp d
  ·exact c
  ·exact neg_eq_zero.mp b
  exact a
 apply hn
 funext ⟨i,j,t⟩
 exact row_zero _ (zr i j) t
theorem longPrice (f:Frame S T V Hi Lo p)
  (dh:Hi.natDegree=V) (hv:576<V) (len:3≤T) (lo:V+576<S.U.natDegree)
  (de:S.e.natDegree≤192) (dp:p.natDegree≤192):Cut S ((V+576+S.U.natDegree)/3):=by
 have t:=f.top
 obtain ⟨ph,po⟩:=packed f de dp
 obtain ⟨_,_,pu,pe⟩:=f.pack le_rfl
 let P:=square Hi 1 S.U (S.e^S.ℓ) 576
 have pk (z):Packed S 1 S.ℓ (192+576) (P z):=by
  have a:Packed S 1 0 192 (pick Hi 1 z.1):=by unfold pick;split;exact ph;exact po
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pe
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show 192+0+z.2.2.val≤192+576 by omega)
 have top (z):(P z).natDegree≤V+S.U.natDegree+576:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   apply Nat.add_le_add
   ·unfold pick
    split
    ·exact dh.le
    simp
   unfold pick
   split
   ·exact le_rfl
   rw[natDegree_pow,f.len]
   omega
  rw[natDegree_X_pow];omega
 have count:(192+576+1)*3<Fintype.card (Bool × Bool × Fin (576+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  decide
 obtain ⟨q,hq,dq,cut⟩:=interpolateWith S P 1 S.ℓ (192+576) 3 _ pk top
  (independent f dh hv lo) (by rwa[f.len]) count
 exact ⟨3,by decide,q,hq,by omega,cut⟩
end Recovery63
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
