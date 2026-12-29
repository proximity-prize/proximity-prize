import ProximityPrize.SubmissionBinaryLower.BlockInfClear51
import ProximityPrize.SubmissionBinaryLower.FourthRoofLift49
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ub7
open ulB
open Polynomial ubi ubw ucq
open ucK uck ucz ubo
open ufW ucV
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open uda udC udH ucT.Weighted
theorem uBXE
  {K':Type} [Field K'] [CharP K' 2] [Fintype K']
  {I' R':Type} [Fintype I'] [DecidableEq I'] [Fintype R']
  {w W WF s q T H J d d1 h e β:ℕ} {bonus:K'->ℕ} (hw:1<w) (hs:1<= s) (hH:H<= T)
  (x:I' ↪ K') (y:I'->K'[X]) (hy: ∀ i,(y i).natDegree<= q)
  (k m b:I'->ℕ) (reg:R'->I') (br:R'->ℕ)
  (R₀:Finset I') (extra:ℕ)
  (cover: ∀ i∈R₀,∃ r,reg r=i/\br r=extra)
  (marks: ∀ i,b i≠0 -> ∃ r,reg r=i/\br r=b i)
  (fc:KerDIdx w WF 1->K'[X]) (F:ContactPoly (Polynomial K'))
  (heq:F = ∑ e,cC (fc e)*ucS e.1) (height:mixed q F<= H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F<= WF) (hwf:w-1<= WF)
  (hirrK:Irreducible (liftCRat F)) (total:totalDegree F=5)
  (quartic:(F.coeff 1).natDegree=4) (fdeg: ∀ j,(F.coeff j).natDegree<=5)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
  (kreg: ∀ r,k (reg r)=2) (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (U:Finset I') (S:Finset K') (P₀:K'-> K'[X]) (t:K'[X])
  (p:FixedData F x y k U S P₀ t H)
  (room:T+s*H+H< Fintype.card K') (tr:t.natDegree< Fintype.card K')
  (size:T+s*H+(J+4*s)*H< S.card) (qh:q<= H) (sj:s<= J) (even:s%2=0)
  {A:Type} [Fintype A] (R:Finset I') (high:∀i∈R,h<= resultantOrder (m i) (k i) s)
  (mov:Travel A F x y R S P₀ t s (J+4*s) w (W+s*(WF-(w-1))) (T+s*H) h bonus)
  (ww:w=1048575) (ss:s=2200) (jj:J=13537)
  (lo:w*(J+4*s)<= W+s*(WF-(w-1))) (r:Ready F S (WF-(w-1)) e β)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial K')) (E:Finset K'),Q≠0/\Q.natDegree<= J+4*s /\
   E.card<= Fintype.card R'*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<= T+s*H) /\
   ubm Q w+2*extra*R₀.card<= W+s*(WF-(w-1)) /\
   (∀ i,(k i=0->uht.fibre F (x i) (y i) 1≠0)->bill (k i) (m i) s d d1 (i∈U)<= lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,z∈S -> ∀ (Az:Finset I'),(P₀ z).natDegree<= w->evalContact (ubu F z) (P₀ z)=0 ->
    (∀ i,i∈Az↔(P₀ z).eval (x i)=(y i).eval z) ->
    (∀i,k i=0→i∈Az->(uht.fibre F (x i) (y i) 1).eval z≠0) ->
    W<(∑ i,if i∈Az then 2*fitted (k i) (m i) d d1 (i∈U) else 2*b i)+4*s*t.natDegree+bonus z ->
    BCHKSSubstitutionVanish.triEval Q z (P₀ z)=0:=by
 let JB:=(W+11000*e)/(w-1)
 have exRows:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have exCols:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have hae:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (Rows e (β*2200) (T+s*H)⊕A⊕p.Charge s J (T+s*H) d d1) +
    Fintype.card (TotalSlots w (W+11000*e-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w (W+11000*e) s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[exRows,exCols,add_zero,add_zero]
  exact surplus
 obtain ⟨e,law⟩:=p.uBOt w W WF s q T J d d1 e β bonus h R mov hw slope.le inv fweight hwf hy height
  room tr size qh sj even ww ss jj lo r
 obtain ⟨u,v,n,td,pr,re,_,ez⟩:=udj.uA0C hw hs hH (le_refl JB) x y hy k m reg
  (Empty.elim:Empty->I') br Empty.elim fc F heq height hirr slope inv hirrK total fdeg ord exactOrd
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) e hae
 have deg:=udj.uq4 F (source q T u) s J (fdeg 0) quartic.le td
 refine uAru (W:=W) hw hs x y reg R₀ extra k m b br cover marks
  fc F heq height hirr slope inv fweight hwf quartic ord kreg regF
  u v n deg pr re U S P₀ t p ww ss r ?_
 intro ord
 exact law u td n deg (fun i hi a b hh=>ord i a b (hh.trans_le (high i hi))) ez
end
end ProximityPrize.SubmissionBinaryLower.ub7
namespace ProximityPrize.SubmissionBinaryLower.ub7.ulB
open Polynomial ucn ubi ubY ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucD ucD.N47 ucD.uc3
open ubQ ubQ.ub2 ubQ.ub2.ubr
open ubQ.ub2.ubr.LinearJet.Pencil.Reduced.uez
open ucP (ulj)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:ubN}
section
theorem oddF (D:ubN) (i:Fin 3):D.f0.coeff (2*i.val+1)=(D.gj i).derivative:=by
 rw[D.uqE,ulj]
theorem evenF (D:ubN) (i:Fin 3):D.f0.coeff (2*i.val)=Mi D i:=D.uvp i
theorem odd_one (D:ubN):D.f0.coeff 1=(D.f1.coeff 0).derivative:=by
 rw[show D.f1.coeff 0=D.gj 0 from D.ukh 0]
 exact oddF D 0
theorem drop_der (P:K[X]) (h:P.derivative≠0):P.derivative.natDegree+1<= P.natDegree:=by
 apply natDegree_derivative_lt
 intro z
 exact h (by rw[eq_C_of_natDegree_eq_zero z,derivative_C])
theorem grade_h {e:ℕ} (jet:uj3 D e):
  Cap (1048575+e) (D.W_F-1048574) D.f1:=by
 intro j hj
 have b:=le_natDegree_of_ne_zero hj
 rw[D.uhq] at b
 have nz:j%2≠1:=fun h=>hj (D.uAAj j h)
 let i:Fin 3:=⟨j/2,by omega⟩
 have t:=(u07 jet i).1
 have ij:2*i.val=j:=by dsimp only[i];omega
 rw[ij,show wY=1048575 by rfl] at t
 rw[show D.f1.coeff j=D.gj i by rw[<-ij,D.ukh],mul_comm _ j,mul_add]
 omega
theorem grade_f {e:ℕ} (jet:uj3 D e) (j:ℕ) (nz:D.f0.coeff j≠0):
  (D.f0.coeff j).natDegree+(1048575+e)*j+1<=(D.W_F-1048574)+(1048575+e):=by
 have b:=(le_natDegree_of_ne_zero nz).trans D.uj0
 let i:Fin 3:=⟨j/2,by omega⟩
 have t:=u07 jet i
 simp only[wY] at t
 by_cases z:2*i.val=j
 .rw[show D.f0.coeff j=Mi D i by rw[<-z,evenF],mul_comm _ j,mul_add]
  rw[z] at t
  omega
 have ij:2*i.val+1=j:=by dsimp only[i] at z ⊢;omega
 rw[<-ij,oddF] at nz ⊢
 have d:=drop_der _ nz
 rw[mul_comm _ (2*i.val+1),add_mul,one_mul,mul_add]
 omega
theorem grade_zero (D:ubN):(D.f0.coeff 0).natDegree+1<=(D.W_F-1048574)+1048575:=by
 rw[show D.f0.coeff 0=Mi D 0 from evenF D 0]
 have c:=uvy D 0
 simp only[Fin.val_zero,mul_zero,zero_mul,add_zero] at c
 omega
theorem uCNZ {e:ℕ} (ep:0< e) (jet:uj3 D e) (ct:ChartNative47 D):
  (D.f1.coeff 0).natDegree=D.W_F-1048574/\D.f1.coeff 0≠0:=by
 have low:5242875<= D.W_F+1:=D.hWF_lo
 suffices hi:D.W_F-1048574<=(D.f1.coeff 0).natDegree by
  have n:D.f1.coeff 0≠0:=by
   intro z
   rw[z,natDegree_zero] at hi
   omega
  have c:=grade_h jet 0 n
  exact ⟨by omega,n⟩
 by_contra! less
 have cap:WeightedCap 1048575 (D.W_F-1048575) D.f1:=by
  intro j jn
  by_cases z:j=0
  .subst j;omega
  have c:=grade_h jet j jn
  have b:0< e*j:=Nat.mul_pos ep (by omega)
  rw[add_mul] at c
  rw[mul_comm j 1048575]
  clear * - c b low
  omega
 have fsmall (j:ℕ) (jn:D.f0.coeff (j+1)≠0):
   (D.f0.coeff (j+1)).natDegree+j*1048575<= D.W_F-1048576:=by
  by_cases z:j=0
  .subst j
   rw[zero_add,odd_one] at jn ⊢
   have c:=drop_der _ jn
   omega
  have c:=grade_f jet _ jn
  have b:0< e*j:=Nat.mul_pos ep (by omega)
  rw[mul_add,mul_one,add_mul,mul_comm 1048575 j] at c
  omega
 have tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX:=by
  intro j jn
  rw[coeff_divX] at jn ⊢
  exact fsmall j jn
 have h0:=uAi0 D tail cap
 rcases ct.inf with t|t
 .obtain ⟨j,jn,eq⟩:=uABd _ _ ct.fw t
  unfold f at eq jn
  rw[coeff_map,show mapRingHom ι (D.f0.coeff j)=(D.f0.coeff j).map ι from rfl,natDegree_map] at eq
  rw[coeff_map] at jn
  have n:D.f0.coeff j≠0:=by intro z;rw[z,map_zero] at jn;exact jn rfl
  cases j with
  | zero=>omega
  | succ i=>have t:=fsmall i n;rw[Nat.succ_mul] at eq;omega
 .obtain ⟨j,jn,eq⟩:=uABd _ _ ct.hw t
  unfold h at eq jn
  rw[coeff_map,show mapRingHom ι (D.f1.coeff j)=(D.f1.coeff j).map ι from rfl,natDegree_map] at eq
  rw[coeff_map] at jn
  have n:D.f1.coeff j≠0:=by intro z;rw[z,map_zero] at jn;exact jn rfl
  have t:=cap j n
  unfold N47.H at eq
  omega
end
section
def adjust (u b:K[X]):K[X][X]:=C u.derivative*X+C b*X^2
def remJet (D:ubN) (u b:K[X]):=C u*D.f0+adjust u b*D.f1
theorem uAo1 (u b:K[X]) (β:ℕ) (flat:β=0-> b=0):
  (adjust u b).natDegree<=1+β:=by
 apply natDegree_add_le_of_degree_le
 .exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X];omega)
 by_cases z:β=0
 .rw[flat z,C_0,zero_mul,natDegree_zero];omega
 exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_X_pow];omega)
theorem uBTI (u b:K[X]) (d:ℕ) (ud:0< u.natDegree)
  (bd:b≠0-> b.natDegree+d+1<= u.natDegree):
  Cap d (u.natDegree+(d-1)) (adjust u b):=by
 have x:Cap d d (X:K[X][X]):=by
  intro i hi
  by_cases h:i=1
  .simp[h]
  exact (hi (by simp[coeff_X,Ne.symm h])).elim
 apply Cap.add
 .exact ((Cap.const u.derivative (natDegree_derivative_le u)).mul x).mono (by omega)
 by_cases h:b=0
 .rw[h,C_0,zero_mul];exact Cap.zero
 have:=bd h
 exact ((Cap.const b le_rfl).mul (x.pow 2)).mono (by omega)
theorem rem_form (D:ubN) (u b:K[X]):
  remJet D u b=C u*D.f0+(C u.derivative*(X*D.f1)+C b*(X*(X*D.f1))):=by
 rw[remJet,adjust,add_mul,pow_two,mul_assoc,mul_assoc,mul_assoc]
theorem rem_zero (D:ubN) (u b:K[X]):(remJet D u b).coeff 0=u*Mi D 0:=by
 rw[rem_form,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  show D.f0.coeff 0=Mi D 0 from evenF D 0]
 simp[mul_coeff_zero]
theorem rem_one (D:ubN) (u b:K[X]):(remJet D u b).coeff 1=(u*D.gj 0).derivative:=by
 rw[rem_form,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  show D.f0.coeff 1=(D.gj 0).derivative from oddF D 0,coeff_X_mul,coeff_X_mul,
  show D.f1.coeff 0=D.gj 0 from D.ukh 0,derivative_mul]
 simp[mul_coeff_zero,add_comm]
theorem rem_more (D:ubN) (u b:K[X]) (i:ℕ):
  (remJet D u b).coeff (i+1+1)=u*D.f0.coeff (i+1+1)+
   (u.derivative*D.f1.coeff (i+1)+b*D.f1.coeff i):=by
 rw[rem_form,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,coeff_X_mul]
theorem rem_odd (D:ubN) (u b:K[X]) (i:Fin 3):
  (remJet D u b).coeff (2*i.val+1)=(u*D.gj i).derivative:=by
 by_cases z:i=0
 .subst i;exact rem_one D u b
 let j:=2*i.val-1
 have e:j+1=2*i.val:=by
  have q:i.val≠0:=by intro he;exact z (Fin.ext he)
  dsimp only[j];omega
 rw[<-e,rem_more,e,oddF,D.ukh,D.uAAj j (by omega),mul_zero,add_zero,derivative_mul,add_comm]
theorem rem_even (D:ubN) (u b:K[X]) (i:Fin 3):
  (remJet D u b).coeff (2*i.val+1+1)=
   u*D.f0.coeff (2*i.val+1+1)+b*D.gj i:=by
 rw[rem_more,D.uAAj _ (by omega),mul_zero,zero_add,D.ukh]
theorem clear_even (T R V M g:K[X]):
  (T*V*M+(R*T).derivative*g)*V=
   T*(M*V^2+(R*V*g).derivative)+R*(T*V*g).derivative:=by
 simp only[derivative_mul]
 linear_combination -(R*T*(V.derivative*g+V*g.derivative))*CharTwo.two_eq_zero (R:=K[X])
theorem clear_cost (T R V M g:K[X]) (W d k:ℕ)
  (tn:T≠0) (vn:V≠0) (vd:V.natDegree=T.natDegree+d) (rd:R.natDegree<= T.natDegree)
  (c:(M*V^2+(R*V*g).derivative).natDegree+k<=2*T.natDegree+W)
  (p:(T*V*g).derivative.natDegree+k<=2*T.natDegree+W)
  (nz:T*V*M+(R*T).derivative*g≠0):
  (T*V*M+(R*T).derivative*g).natDegree+(k+2*d)<=(T*V).natDegree+W:=by
 have a:((T*V*M+(R*T).derivative*g)*V).natDegree+k<=3*T.natDegree+W:=by
  rw[clear_even]
  refine (Nat.add_le_add_right (natDegree_add_le _ _) k).trans ?_
  have l:=natDegree_mul_le (p:=T) (q:=M*V^2+(R*V*g).derivative)
  have r:=natDegree_mul_le (p:=R) (q:=(T*V*g).derivative)
  omega
 rw[natDegree_mul nz vn] at a
 rw[natDegree_mul tn vn]
 omega
end
section
structure Columns (D:ubN) (T R V:K[X]) (d:ℕ):Prop where
 tn:T≠0
 vn:V≠0
 vd:V.natDegree=T.natDegree+d
 rd:R.natDegree<= T.natDegree
 p0:(T*V*D.gj 0).derivative.natDegree<=2*T.natDegree+D.W_F
 p1:(T*V*D.gj 1).derivative.natDegree+2*d<=2*T.natDegree+D.W_F
 p2:(T*V*D.gj 2).derivative.natDegree+4*d<=2*T.natDegree+D.W_F
 m1:(Mi D 1*V^2+(R*V*D.gj 0).derivative).natDegree<=2*T.natDegree+D.W_F
 m2:(Mi D 2*V^2+(R*V*D.gj 1).derivative).natDegree+2*d<=2*T.natDegree+D.W_F
 m3:(R*V*D.gj 2).derivative.natDegree+4*d<=2*T.natDegree+D.W_F
variable {T R V:K[X]} {d:ℕ}
theorem Columns.residual (a:Columns D T R V d):
  Cap d ((T*V).natDegree+D.W_F) (remJet D (T*V) (R*T).derivative):=by
 let δ:=remJet D (T*V) (R*T).derivative
 have b:δ.natDegree<=6:=natDegree_add_le_of_degree_le
  (natDegree_mul_le.trans (by rw[natDegree_C];have h:=D.uj0;omega))
  (natDegree_mul_le.trans (by
   have h:=uAo1 (T*V) (R*T).derivative 1 (by intro h;contradiction)
   rw[D.uhq]
   omega))
 intro j hj
 have jb:=(le_natDegree_of_ne_zero hj).trans b
 have td:=(natDegree_mul a.tn a.vn).trans (congrArg (T.natDegree+·) a.vd)
 interval_cases j
 .rw[rem_zero,mul_zero,add_zero]
  have m:=uvy D 0
  simp only[Fin.val_zero,mul_zero,zero_mul,add_zero] at m
  exact natDegree_mul_le.trans (Nat.add_le_add_left m _)
 .rw[rem_one,mul_one]
  have h:=a.p0
  omega
 .have eq:(remJet D (T*V) (R*T).derivative).coeff 2=T*V*Mi D 1+(R*T).derivative*D.gj 0:=by
   have q:=rem_even D (T*V) (R*T).derivative 0
   rw[show D.f0.coeff (2*(0:Fin 3).val+1+1)=Mi D 1 from evenF D 1] at q
   exact q
  rw[eq] at hj ⊢
  simpa only [zero_add,mul_comm d 2] using clear_cost T R V (Mi D 1) (D.gj 0) D.W_F d 0
   a.tn a.vn a.vd a.rd (by simpa using a.m1) (by simpa using a.p0) hj
 .rw[show (3:ℕ)=2*(1:Fin 3).val+1 by rfl,rem_odd]
  have h:=a.p1
  simp only[Fin.val_one]
  omega
 .have eq:(remJet D (T*V) (R*T).derivative).coeff 4=T*V*Mi D 2+(R*T).derivative*D.gj 1:=by
   rw[show (4:ℕ)=2*(1:Fin 3).val+1+1 by rfl,rem_even]
   rw[show 2*(1:Fin 3).val+1+1=2*(2:Fin 3).val by rfl,evenF]
  rw[eq] at hj ⊢
  have h:=clear_cost T R V (Mi D 2) (D.gj 1) D.W_F d (2*d) a.tn a.vn a.vd a.rd a.m2 a.p1 hj
  omega
 .rw[show (5:ℕ)=2*(2:Fin 3).val+1 by rfl,rem_odd]
  have h:=a.p2
  simp only[Fin.val_two]
  omega
 .have eq:(remJet D (T*V) (R*T).derivative).coeff 6=T*V*0+(R*T).derivative*D.gj 2:=by
   rw[show (6:ℕ)=2*(2:Fin 3).val+1+1 by rfl,rem_even,
    coeff_eq_zero_of_natDegree_lt (D.uj0.trans_lt (by decide))]
  rw[eq] at hj ⊢
  have h:=clear_cost T R V 0 (D.gj 2) D.W_F d (4*d) a.tn a.vn a.vd a.rd
   (by simpa using a.m3) a.p2 hj
  omega
theorem Columns.correction {e β:ℕ} (a:Columns D T R V (1048575+e))
  (flat:β=0->(R*T).derivative=0):
  Nonempty (Shift D.f0 D.f1 (1048575+e) (D.W_F-1048574) e β):=by
 let u:=T*V
 let b:=(R*T).derivative
 have ad:=uAo1 u b β flat
 refine ⟨⟨u,adjust u b,remJet D u b,mul_ne_zero a.tn a.vn,?_,?_,?_,ad,?_⟩⟩
 .rw[remJet,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 .have du:u.natDegree=T.natDegree+T.natDegree+(1048575+e):=by
   unfold u
   rw[natDegree_mul a.tn a.vn,a.vd,add_assoc]
  apply uBTI _ _ _ (by omega)
  intro bn
  have r:=(drop_der _ bn).trans natDegree_mul_le
  have h:=a.rd
  change b.natDegree+1<= R.natDegree+T.natDegree at r
  omega
 .have lo:5242875<= D.W_F+1:=D.hWF_lo
  exact a.residual.mono (by unfold u;omega)
 .apply natDegree_add_le_of_degree_le
  .exact natDegree_mul_le.trans (by rw[natDegree_C];have h:=D.uj0;omega)
  exact natDegree_mul_le.trans (by rw[D.uhq];omega)
theorem uCac {e β:ℕ} (ep:0< e) (jet:uj3 D e)
  (ct:ChartNative47 D) (sl:D.F.natDegree<=1)
  (a:Columns D T R V (1048575+e))
  (flat:β=0->(R*T).derivative=0):
  Roof D.F (D.W_F-1048574) e β:=by
 obtain ⟨hd,hn⟩:=uCNZ ep jet ct
 have hc:=grade_h jet
 have hy:=D.uhq.le
 have fc:=grade_f jet
 have fz:=grade_zero D
 have fo:=odd_one D
 have sh:=a.correction flat
 unfold ubN.f1 at hn hd hc hy fo sh
 unfold ubN.f0 at fc fz fo sh
 exact ⟨sl,hn,hd,hc,hy,fc,fz,fo,sh⟩
end
end
end ProximityPrize.SubmissionBinaryLower.ub7.ulB
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
namespace uez
open ub7.ulB
theorem uCXE (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
  (pa:udK.ueG S 84 f.a)
  {z:K} (hz:z∈S) (h0:z=u.z\/z∈u.V) (h:safe v g z) {e:ℕ} (de:excess v z=e)
  (ep:0< e):
  Columns (pin.d z hz).D (p.r z*v.t) (p.r₁*v.t) v.V (wY+e):=by
 let D:ubN:=(pin.d z hz).D
 have good:p.Good z:=h0.elim (fun h=> h.symm ▸ u.hz) (u.good z)
 let T:=p.r z*v.t
 have tn:T≠0:=mul_ne_zero good.rn v.tn
 have vn:v.V≠0:=by
  intro n
  unfold excess at de
  rw[n,natDegree_zero] at de
  omega
 have vd:v.V.natDegree=T.natDegree+wY+e:=by
  unfold T
  rw[natDegree_mul good.rn v.tn]
  unfold excess at de
  omega
 obtain ⟨U,sz,rd,sm⟩:=uAlV u pin hq pa h0 good
 obtain ⟨p0,p1,p2⟩:=odd49 U sz _ _ _ _ _ _ _ _ _ _ sm
 have wide:4*(wY+e)<= g.WF:=by
  have:=h.1
  have lo:=(pin.d z hz).D.hWF_lo
  rw[(pin.d z hz).weight] at lo
  clear * - lo this de
  simp only[wY] at *
  omega
 obtain ⟨co,bo,ao⟩:=uAkX _ _ _ _ _ _ _ _ _ _ tn rfl rd vn vd wide p0 p1 p2
 obtain ⟨q0,q1,q2⟩:=even49 U sz _ _ _ _ _ _ _ _ _ _ sm
 have m0:(w.M0 z).natDegree<= g.WF:=by
  rw[pin.m0 z hz,<-(pin.d z hz).weight]
  simpa using uvy D 0
 obtain ⟨c1,b1,a1⟩:=uA86 _ _ _ _ _ _ _ _ _ _ (wY+e) _ tn rfl rd vn (by simpa only [add_assoc] using vd) wide m0 q0 q1 q2
 rw[<-(pin.d z hz).weight] at co bo ao c1 b1 a1 wide
 rw[pin.c z hz] at co c1
 rw[pin.b z hz] at bo b1
 rw[pin.a z hz] at ao a1
 rw[pin.m1 z hz] at c1
 rw[pin.m2 z hz] at b1
 exact ⟨tn,vn,by simpa only [add_assoc] using vd,rd,co,bo,ao,c1,b1,a1⟩
theorem uAWg (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
  (pa:udK.ueG S 84 f.a)
  (M:Finset K) (ok:∀z∈M,z∈u.V/\safe v g z)
  (β:ℕ) (flat:β=0-> p.r₀.derivative=0/\p.r₁.derivative=0):
  Ready g.F M (g.WF-1048574) (excess v u.z) β:=by
 intro z hz ep
 obtain ⟨h0,h⟩:=ok z hz
 have he:excess v z=excess v u.z:=by unfold excess;rw[u.same z h0]
 have zS:=(u.good z h0).mem
 let pick:=pin.d z zS
 have sr:pick.D.F.natDegree<=1:=by
  rw[pick.contact]
  exact natDegree_map_le.trans g.slope.le
 have b:β=0->(p.r₁*v.t*(p.r z*v.t)).derivative=0:=by
  intro x
  obtain ⟨d0,d1⟩:=flat x
  have rz:(p.r z).derivative=0:=by
   simp only[LinearJet.Pencil.r,LinearJet.x,map_add,derivative_mul,derivative_C,d0,d1,
    mul_zero,zero_mul,add_zero]
  rw[show p.r₁*v.t*(p.r z*v.t)=p.r₁*p.r z*v.t^2 by ring,derivative_mul,
   derivative_mul,d1,rz,derivative_pow,CharTwo.natCast_eq_mod]
  simp
 have cols:=uCXE u pin hq pa zS (.inr h0) h he ep
 have jet:=roof48 u pin hq pa zS (.inr h0) h he
 have ans:=uCac ep jet (pin.chart z zS) sr cols b
 rw[(pin.d z zS).contact,(pin.d z zS).weight] at ans
 exact ans
end uez
end LinearJet.Pencil.Reduced
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open uht
namespace udl
open ub7.ulB
section
def uky (q H e β:ℕ):ℤ:=
 (197321300+4840000*(β:ℤ))*e*(470000000*q+2200*H+1)
def ula (q H M dt β:ℕ):ℤ:=
 (1-(β:ℤ))*(1658000*dt+4425000*M)*(470000000*q+2200*H+1)
def uhF (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ):ℤ:=
 ueB q (W+11000*e) WF H n₀ n₁ n₃ nᵣ nₑ M dt o d
    + 2*ula q H M dt β-uky q H e β
def ugR (t n₀ n₁ n₃ L M dt B o d e β:ℕ):Prop:=
 31785861241081+120384304*n₃+(if 2<=o then 6226023222+562117906*d else 4872183446*o+555046127*d) <
 100000000*t+138298658*n₀+129266102*n₁+511440277*L+218679125*M+148440476*dt+81673*B+
  (if β=0 then 176824320*e+12127759*dt+32367513*M else 159122765*e)
theorem u7U (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:ℕ)
  (hp:0<q) (hl:5*q<= H) (hi:H<=42*q)
  (p0:0 < uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β)
  (p1:0 < uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β):
  0 < uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have eq:(37*(q:ℤ))*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β =
   ((42*(q:ℤ))-H)*uhF q W WF (5*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β +
   ((H:ℤ)-5*q)*uhF q W WF (42*q) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
  unfold uhF ueB ula uky uhE uc6 slot
  push_cast;ring
 by_contra! hle
 have hL:37*(q:ℤ)*uhF q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d e β<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ)-5*q:=by omega
 have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)-5*q\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
end
section
theorem u7B
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (9138*A48-1+392*(nᵣ:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
theorem u7A
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 1 (9138*A48-1+392*(nᵣ:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
end
section
theorem u7D
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (9138*A48-1+392*(nᵣ:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (5*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
theorem u7C
  (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d e β:ℕ)
  (part:n₀+n₁+n₃+nᵣ+nₑ=2097152)
  (bl:β<=1) (pass:ugR t n₀ n₁ n₃ L M dt B o d e β):
  0 < uhF 2 (9138*A48-1+392*(nᵣ:ℤ)+6262*L+2200*n₃+10384*M+8800*dt+B)
    ((t:ℤ)+5242874) (42*2) n₀ n₁ n₃ nᵣ nₑ M dt o d e β:=by
 have nr:(nᵣ:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-nₑ:=by omega
 rcases (show β=0\/β=1 by omega) with rfl|rfl <;>
  norm_num[ugR,uhF,ula,uky,ueB,uhE,uc6,feeRows,A48,slot,graphBill,
   ulu.1,ulu.2,
   ult.1,ult.2,
   ulx.1,ulx.2,
   ulw.1,ulw.2,
   ulv.1,ulv.2,
   ulz.1,ulz.2,
   uly.1,uly.2,
   ul1.1,ul1.2,
   ul0.1,ul0.2,nr] at pass ⊢<;>split_ifs at pass ⊢<;>omega
end
section
variable {u₀ u₁:I-> K} {q:ℕ} (f:Model u₀ u₁ q)
def Allowance (U:Finset I) (S:Finset K) (P:K-> K[X]) (t:K[X]) (p:Data f U S P t) (β:ℕ):Prop:=
  (Fintype.card (p.Charge 2200 13537 (470000000*q+2200*mixed q f.F) 7700 9761):ℤ)
   + ula q (mixed q f.F) U.card t.natDegree β <=
   slot q (mixed q f.F) (count f.k 0) U.card t.natDegree
theorem u8B (hq:q=1\/q=2) (wfLo:5242874<= f.WF) (U:Finset I) (L dt B o d e β:ℕ) (bl:β<=1)
  (height:mixed q f.F<=42*q) (lower:5*q<= mixed q f.F)
  (nₑ:ℕ) (part:count f.k 0+count f.k 1+count f.k 3+(regular f).card+nₑ=2097152)
  (pass:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card dt B o d e β):
  0< uhF q ((ufJ f U L+8800*dt+B:ℕ):ℤ) f.WF (mixed q f.F)
   (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card nₑ U.card dt o d e β:=by
 have W:((ufJ f U L+8800*dt+B:ℕ):ℤ)=9138*A48-1+392*((regular f).card:ℤ)+6262*L+
   2200*(count f.k 3:ℤ)+10384*U.card+8800*dt+B:=by
  have hc:(three f).card=count f.k 3:=rfl
  unfold ufJ A48
  omega
 rw[W]
 have F:(f.WF:ℤ)=((f.WF-5242874:ℕ):ℤ)+5242874:=by omega
 rw[F]
 apply u7U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) lower height
 .rcases hq with rfl|rfl
  .exact u7B _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  .exact u7D _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
 .rcases hq with rfl|rfl
  .exact u7A _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
  .exact u7C _ _ _ _ _ _ _ _ _ _ _ _ _ _ part bl pass
