import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.NativeGap65
import ProximityPrize.SubmissionBinaryLower.PriceJoin60
import ProximityPrize.SubmissionBinaryLower.FourthPrSelect48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47





set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open B6407ScaledShearPullback (denominator)
open B6407Prefix.Sphere47 (Account65)
set_option maxHeartbeats 2000000
open Fourth47 Fourth47.Family47 Fourth47.Family47.LinearJet.Pencil.Reduced.Roof47
theorem move_core_cap48 (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
  (input:NativeInputs A r)
  (low:D.n0+D.n1≤18600)
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤311357926+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤313582256+1145*(D.n3:ℤ))
  (hard:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (bad:¬CrossObjective6430 D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,TSupport51 data cut (T₀^2*U) T₀)
  (degree:U.natDegree≤cut.natDegree)
  (ix sl:ℕ) (e:JetRoof48 D ix) (si:sl ≤ ix)
  (ht:(denominator (D.gj 2)).natDegree+4*T₀.natDegree≤(D.gj 2).natDegree)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
  (hm:spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(B6407H16Total.nativeExceptional D:ℤ)<288202000000)
  :
  Account65 D cut T₀ U ix:=by
 have no:¬ terminalPrices (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ):=by
  intro obj
  apply bad
  unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
  simp only[terminalCoordinates] at obj
  unfold CrossObjective6430
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right; left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 obtain ⟨cor,extra⟩:=(terminal_move_reduction47 cut (T₀^2*U) T₀ (by rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow];omega) tn cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42 hard (by by_contra h;exact bad (eighth_or_paid64 A B r h))).resolve_left no
 have cheap:evenObjective47 (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ)<286382 :=
  lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1310*(2*x 4+x 5)≤311357926+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤313582256+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 rw[natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at extra
 push_cast at extra
 have core:Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ):=
  ⟨rows,hz,hshort,htight,cor,cheap,lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
   lt_of_not_ge (fun h=>no (Or.inl h))⟩
 have ta:Move48.tail51 (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ) (B6407H16Total.nativeExceptional D):=by
  refine ⟨by positivity,?_⟩
  have c:=Int.cast_lt (R:=ℚ).mpr tail
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have mv:Move48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
   (B6407H16Total.nativeExceptional D) cut.natDegree T₀.natDegree U.natDegree ix sl (rebate49 D cut (T₀^2*U)):=
  ⟨core,ta,native_roof_rows48 e data input,by positivity,by positivity,by positivity,
   by positivity,by exact_mod_cast si,
   by simp only[terminalCoordinates];exact_mod_cast ht,
   by simp only[terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only[xx],
   by simp only[terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only[xx],
   by simp only[terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx,
   by positivity⟩
 have cross3:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)<277833000000:=by
  by_contra! h
  apply bad
  unfold CrossObjective6430
  iterate 3 right
  left
  have ee:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
  linarith only[h,ee]
 have spend:=spend60 (x:=terminalCoordinates A B r)
   (z:=((denominator (D.gj 2)).natDegree:ℚ))
   hard (by simp only[terminalCoordinates];exact_mod_cast low)
   (by simp only[terminalCoordinates];exact_mod_cast cross3) mv (by exact_mod_cast degree) extra
 rw[native_gap65 data input (by omega) (by omega)] at spend
 simpa only [Account65,terminalCoordinates,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using spend
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 900000
open B6407Prefix.Sphere47 (Account65 UnitPriceG60)
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open AlphaTerminalLog6430 AlphaTerminalLog6430.Motion47
local notation "L₀" => AlgebraicClosure K
open B6430Wall1R
variable {p} {z y:K} {m n:K[X]}
private theorem step48 (a b w i:ℕ)
  (ha:a+4*i+5242874≤ w) (hb:b+2*i+2+5242874≤2097152+w):
  let sl:=min i (min (w-(a+4*i+5242874)) (2097152+w-(b+2*i+2+5242874)))
  a+4*i+sl+5242874≤ w∧b+2*i+sl+2+5242874≤2097152+w:=by
 dsimp only
 omega
open Reduced.Roof47
theorem Spec47.ledger48 {s:KerD45Syzygy D} {wR:f.Rich}
  (b:Reduced.Equiv.Agree wR y s) (h:GInput47 s) (g:p.Good y)
  (a:p.Spec47 z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.wj47 z m))
  {T₀ U V:K[X]} (tp:TInput47 D T₀) (cp:IsCoprime (p.r y) T₀)
  (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^98000)
  (degree:U.natDegree≤(p.r y).natDegree)
  (ix:ℕ) (e:JetRoof48 D ix)
  (ha:(D.gj 2).natDegree+4*ix+5242874≤ D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F)
  (tail:1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(B6407H16Total.nativeExceptional D:ℤ)<288202000000)
  :Account65 D (p.r y) T₀ U ix:=by
 obtain ⟨u,v,w,R,T,A,B,input,sh,tg,bad,zero,⟨data⟩⟩:=move_fit47 h
 have un:U≠0:=left_ne_zero_of_mul (show U*V≠0 from hu ▸ j.hn y g.mem)
 have moved (d:A.TerminalData B w):TSupport51 d (p.r y) (T₀^2*U) T₀:=by
  apply a.support47 b input d g flat c tp.tn cp hu cv du
  intro x h kind site pr hx
  exact tp.price d input.p0 input.bn input.qn input.p2 input.q2 input.r2 x h kind site pr
 obtain ⟨_,_,a0,b0,e0,_⟩:=tp.charges
 have ht:=move_core47 (D:=D) (T₀:=T₀) ⟨a0,e0⟩
 let sl:=HeightSlack47 D ix
 obtain ⟨la,lb⟩:=step48 _ _ _ _ ha hb
 have det:=det_cap input data ix sl la lb
 exact move_core_cap48 _ _ _ g.rn tp.tn un input (by have:=h.weighted52.2.1;omega) sh tg (h.guard A B w) bad zero moved
  degree ix sl e (min_le_left _ _) ht la lb det tail
theorem priceG60:UnitPriceG60:=by
 intro D s h
 obtain ⟨p,q,r,R,T,A,B,input,sh,tg,bad,zero,⟨data⟩⟩:=move_fit47 h.1
 have moved (d:A.TerminalData B r):TSupport51 d 1 (1^2*1) 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 have e:=(Plain60.unitRoof60 D).1
 obtain ⟨la,lb⟩:=step48 _ _ _ 0 e.1 e.2.1
 have det:=det_cap input data _ _ la lb
 have ht:=(move_core47 (D:=D) (T₀:=1) (by simp))
 exact (move_core_cap48 _ _ _ one_ne_zero one_ne_zero one_ne_zero input
  (by have:=h.1.weighted52.2.1;omega) sh tg (h.1.guard A B r) bad zero moved
  le_rfl 0 _ e (min_le_left _ _) ht la lb det h.2).paid
end Pencil
end LinearJet
end
end Family47
end
section
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}
namespace Equiv
variable {U:Finset K}
open Span47
private theorem split_hasse49 {k:ℕ} {u:K→ K[X]} (h:Param47 S k u):
  Param47 S k (fun z=>hasseDeriv 2 (u z)):=by
 intro n
 obtain ⟨p,hp,e⟩:=h (n+2)
 refine ⟨C (((n+2).choose 2:ℕ):K)*p,natDegree_mul_le.trans (by simpa using hp),?_⟩
 intro z hz
 simp only[hasseDeriv_coeff,eval_mul,eval_C,e z hz]
private noncomputable def split_row49 (κ a b c r s:K[X]):=
 op a κ (Ndom*(b*(a*r+b*s)^2+c*((a*b).derivative)^2))
private theorem split_param49 {a b c r s:K→ K[X]} (κ:K[X])
  (ha:Param47 S 84 a) (hb:Param47 S 84 b) (hc:Param47 S 84 c)
  (hr:Param47 S 84 r) (hs:Param47 S 84 s):
  Param47 S 588 (fun z=>split_row49 κ (a z) (b z) (c z) (r z) (s z)):=by
 have K0:=Param47.const (S:=S) κ
 have D0:=Param47.const (S:=S) Ndom
 have uq:=(ha.mul hb).deriv
 have l:=(ha.mul hr).add (hb.mul hs)
 have w:=D0.mul ((hb.mul (l.pow 2)).add (hc.mul (uq.pow 2)))
 exact (((ha.pow 2).mul (split_hasse49 w)).add
  (((ha.mul ha.deriv).add (K0.mul (ha.pow 2))).mul w.deriv)).add
  ((((ha.mul (split_hasse49 ha)).add (ha.deriv.pow 2)).add ((K0.mul ha).mul ha.deriv)).mul w)
private theorem split_num49 (σ:KerD45Syzygy D):
  (D.gj 2*D.gj 1).derivative*σ.R =
   (σ.p.comp (X^2))*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
 have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
 have a:=syzygy_derivative σ 1
 have b:=syzygy_derivative σ 2
 rw[derivative_mul] at a b ⊢
 unfold Mi
 linear_combination D.gj 2*a+D.gj 1*b-two*(D.gj 1*D.gj 2*σ.R.derivative)
private theorem split_shift49 (σ:KerD45Syzygy D) (κ:K[X]):
  ((σ.p.comp (X^2))^2)*split_row49 κ (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 1) (Mi D 2) =
   ((D.gj 2*D.gj 1).derivative)^2*OpSite σ κ:=by
 unfold split_row49 OpSite
 rw[←op_mul_flat _ _ _ _ (derivative_square _)
    (by rw[hasse2_square,derivative_comp_square,zero_pow (by decide:2≠0)]),
   ←op_mul_flat _ _ _ _ (derivative_square _)
    (by rw[hasse2_square,derivative_twice_zero,zero_pow (by decide:2≠0)])]
 apply congrArg (op _ _)
 have he:=congrArg (fun x:K[X]=>x^2) (split_num49 σ)
 linear_combination -Ndom*(D.gj 1)*he
private noncomputable def split_poly49 (g:Model u₀ u₁ q) (κ:K[X]) (t:K):=
 split_row49 κ (((g.F.coeff 1).coeff 4).map (evalRingHom t))
  (((g.F.coeff 1).coeff 2).map (evalRingHom t))
  (((g.F.coeff 1).coeff 0).map (evalRingHom t))
  (((g.F.coeff 0).coeff 2).map (evalRingHom t))
  (((g.F.coeff 0).coeff 4).map (evalRingHom t))
private theorem split_spec49 {z:K} {V:K[X]} {A:Finset I} (d:NativeAt g z V A)
  (σ:KerD45Syzygy d.D) (κ:K[X]):
  ((σ.p.comp (X^2))^2)*split_poly49 g κ z =
   ((d.D.gj 2*d.D.gj 1).derivative)^2*OpSite σ κ:=by
 have E:=split_shift49 σ κ
 rw[(joint_special47 d 2).1,(joint_special47 d 1).1,(joint_special47 d 0).1,
  (joint_special47 d 1).2,(joint_special47 d 2).2] at E
 rw[(joint_special47 d 2).1,(joint_special47 d 1).1]
 exact E
theorem split_ab49 (hq:q=1∨q=2) (win:ResidualWindow g) (many:1000≤ U.card)
  (gs:∀y∈U,Labels47 g P Az (@GTame47) y) (z:K):
  ¬ Labels47 g P Az (@AbInput47) z:=by
 rintro ⟨d,σ,f,_⟩
 have vanish (y:K) (hy:y∈U):split_poly49 g f.κ y=0:=by
  obtain ⟨dy,sy,⟨p,q,r,R,T,A,B,inp,_⟩,_⟩:=gs y hy
  have H:=Span47.clear_normal47 sy f.κ f.mh R T inp.norm
  have e:=split_spec49 dy sy f.κ
  rw[H,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (delta_nonzero sy))
 let T:=insert z U
 have par:Param47 T 588 (split_poly49 g f.κ):=
  split_param49 f.κ (joint_param47 hq win 1 4 T) (joint_param47 hq win 1 2 T)
   (joint_param47 hq win 1 0 T) (joint_param47 hq win 0 2 T) (joint_param47 hq win 0 4 T)
 have pz:=par.interpolate (Finset.subset_insert z U) (by omega) z (Finset.mem_insert_self _ _)
 have ez:split_poly49 g f.κ z=0:=pz.trans (Finset.sum_eq_zero fun y hy=>by rw[vanish y hy,mul_zero])
 have e:=split_spec49 d σ f.κ
 rw[ez,mul_zero,←f.q2,f.oe] at e
 exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ f.qn))
  (mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en) e.symm
end Equiv
end LinearJet.Pencil.Reduced
section
open LinearJet.Pencil.Reduced
theorem close_side48 (price:Equiv.LayerPrice48) (finance:LinearJet.Pencil.Funding48)
  (hq:q=1∨q=2) (win:ResidualWindow g) (rate cap:ℕ)
  (W:Finset K) (large:10000000000000000≤ W.card)
  (gap52:∀z∈W,B6401FactorBound.G_val g.WF g.k (Az z)<72501)
  (bad:∀z∈W,B6407HybridP64.BadOn6407 u₀ u₁ (Az z))
  (stable49:∃nn:ℕ,∀ z∈W,∀ d:NativeAt g z (P z) (Az z),
   (B6407ScaledShearPullback.denominator (d.D.gj 2)).natDegree=nn)
  (side:((∀z∈W,Labels47 g P Az (@GTame47) z) ∧
    rate=1700000000000000000∧cap=5929000000000000000) ∨
   ((∀z∈W,Labels47 g P Az (@AbInput47) z)∧rate=280000000000000000∧cap=5929000000000000000)):
  FamilyPayment u₀ u₁ q W P Az (cap*q):=by
 obtain ⟨A,card,clean⟩:=N47.clean47 g win.lower win.weightCap
 let T:=W \ A
 have t:T⊆W:=Finset.sdiff_subset
 have tc:W.card≤ T.card+21000000000:=by
  have:=Finset.le_card_sdiff A W
  unfold T
  omega
 have lab:((∀z∈T,Labels47 g P Az (@GTame47) z)∧rate=1700000000000000000) ∨
   ((∀z∈T,Labels47 g P Az (@AbInput47) z)∧rate=280000000000000000):=
  side.imp (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩) (fun a=>⟨fun z h=>a.1 z (t h),a.2.1⟩)
 obtain ⟨f,hard,wide,l,w,x,al⟩:=pinnedRate47 hq win (Finset.card_pos.mp (by omega:0< T.card))
  (fun z hz=>clean z (Finset.mem_sdiff.mp hz).2) rate lab
 obtain ⟨nn,stable⟩:=stable49
 have uni49: ∃den:ℕ,∀z∈T,(B6407ScaledShearPullback.denominator (f.a z)).natDegree=den:=by
  refine ⟨nn,?_⟩
  intro z hz
  rw[x.a z hz]
  exact stable z (t hz) (x.d z hz)
 have lin:=f.fullLinear47 hard wide l hq (by omega) uni49
 obtain ⟨U,sub,k,loss,⟨j⟩⟩:=f.linearJet hq (by omega) lin
 have hd:=hard.restrict sub
 have wd:=wide.restrict sub
 let a:=x.restrict sub
 obtain ⟨p⟩:=j.pencil hd (by omega)
 have pa:Span47.Param47 U 84 (f.restrict sub).a:=
  l.elim (fun h=>(h.restrict sub).1) (fun h=>(h.restrict sub).1)
 obtain ⟨u⟩:=p.flatFamily hd pa hq (by omega)
 obtain ⟨v⟩:=p.reduced
 obtain ⟨B,hb,hside⟩:=reserve a p rate
  (al.imp (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩) (fun g=>⟨fun z h=>g.1 z (sub h),g.2⟩))
 obtain ⟨r,ch⟩:=v.choose_anchor47 _ wd hq u a pa B hb
 obtain ⟨M,subm,d,ok⟩:=r.admit hq wd ch
 have wu:M⊆U:=fun z h=>(r.good z (subm h)).mem
 have ws:M⊆W:=(wu.trans sub).trans t
 have cut:W.card≤ M.card+1000000000000:=by have:=r.loss;omega
 have pay {D F:Finset K} (sb:D⊆M)
   (e:F.card≤D.card+1335000000000000000+1000000000000)
   (pool:(D.image r.tag47).card≤90000010000):
   FamilyPayment u₀ u₁ q F P Az (1647000000000000000*q):=by
  have h:=r.pool60 a hq (fun z hz=>bad z (t (sub hz))) ch (fun y hy=>ok y (sb hy)) pool
  apply small_payment47
  clear * - h e hq
  rcases hq with rfl|rfl<;>omega
 rcases hside with ⟨gs,rg⟩|⟨az,ra⟩
 ·have bc:cap=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4282000000000000000*q+1647000000000000000*q by omega]
  by_cases sz:6≤ M.card
  case neg=>
   apply small_payment47
   rcases hq with rfl|rfl<;>omega
  obtain ⟨E,subE,pE,D,sb,skin,pool⟩:=r.pickG48 price finance a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz gs pa (fun z hz=>bad z (t (sub hz)))
  have ew:E⊆W:=subE.trans ws
  refine combine47 ew pE (pay (sb.trans Finset.sdiff_subset) ?_ pool)
  have:=Finset.card_sdiff_add_card_eq_card ew
  omega
 ·have bc:cap=5929000000000000000:=by rcases side with h|h<;>omega
  rw[bc,show 5929000000000000000*q=4282000000000000000*q+1647000000000000000*q by omega]
  by_cases sz:6≤ M.card
  case neg=>
   apply small_payment47
   rcases hq with rfl|rfl<;>omega
  obtain ⟨E,subE,pE,D,sb,skin,pool⟩:=r.pickA48 price a hq win ch (fun z hz=>gap52 z (ws hz)) ok sz az pa (fun z hz=>bad z (t (sub hz)))
  have ew:E⊆W:=subE.trans ws
  refine combine47 ew pE (pay (sb.trans Finset.sdiff_subset) ?_ pool)
  have:=Finset.card_sdiff_add_card_eq_card ew
  omega
end
section
open LinearJet.Pencil.Reduced Sphere47
theorem live_finance48:LinearJet.Pencil.Funding48:=by
 intro D S q f j p z y m s w b h g sp flat c T₀ U V tp cp hu cv du degree ix H
 exact sp.ledger48 b h.1 g flat c tp cp hu cv du degree _ H H.1 H.2.1 h.2
theorem close_main47:Close47:=by
 constructor
 ·intro u₀ u₁ q hq g win P Az V n gs
  exact Equiv.split_ab49 hq win n gs
 refine ⟨Sphere47.scalar51 LinearJet.Pencil.priceG60,?_⟩
 intro u₀ u₁ q hq g win S P Az _ gap52 ⟨nn,stable⟩ bad W sub large cap side
 rcases side with ⟨gl,rfl⟩|⟨ab,rfl⟩
 ·exact close_side48 (@Sphere47.layered51 LinearJet.Pencil.priceG60) live_finance48 hq win
   1700000000000000000 5929000000000000000 W large (fun z hz=>gap52 z (sub hz)) (fun z hz=>bad z (sub hz)) ⟨nn,fun z hz=> stable z (sub hz)⟩ (Or.inl ⟨gl,rfl,rfl⟩)
 ·exact close_side48 (@Sphere47.layered51 LinearJet.Pencil.priceG60) live_finance48 hq win
   280000000000000000 5929000000000000000 W large (fun z hz=>gap52 z (sub hz)) (fun z hz=>bad z (sub hz)) ⟨nn,fun z hz=> stable z (sub hz)⟩ (Or.inr ⟨ab,rfl,rfl⟩)
