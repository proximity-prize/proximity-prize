import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.PackOfJEApply45

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 6000
set_option Elab.async false

private inductive Tariff51 : ℤ → ℤ → Spec → Weight → ℤ → Prop
  | r18 : Tariff51 0 3 (dSpec47 3) ⟨3,3003,730,1144,2994,369,4,13,0,0,3269,30006,29741,3487,13⟩ 333
  | r19 : Tariff51 256 9 auxSpecE45 ⟨22,3003,0,1875,3013,342,172,217,0,216,-13099,30006,18853,9997,36⟩ 413
  | r20 : Tariff51 0 9 auxSpecE45 ⟨1,3000,560,1300,3000,270,70,340,0,0,-30000,30000,26716,67,0⟩ 610
  | r21 : Tariff51 256 0 (dSpec47 0) ⟨0,3000,450,1453,3000,279,64,175,0,0,3185,30000,26735,937,8⟩ 481
  | r22 : Tariff51 0 0 (dSpec47 0) ⟨1,3001,470,1429,2998,286,56,178,0,0,1115,30002,29474,0,8⟩ 360
  | r23 : Tariff51 256 3 (dSpec47 3) ⟨0,3000,726,1154,3000,368,11,6,0,0,1580,30000,25006,1026,13⟩ 348
  | r29 : Tariff51 32 3 (dSpec47 3) ⟨2560,3000,2032,1280,5243,596,62,64,0,0,11104,4608,16,10771,10⟩ 0
  | r30 : Tariff51 32 9 auxSpecE45 ⟨3001,3000,662,2859,6001,1763,186,0,0,846,9179,10458,6705,8248,141⟩ 0
  | r31 : Tariff51 64 9 auxSpecE45 ⟨8,3000,0,1934,3008,662,104,201,0,366,-30000,29350,0,5912,61⟩ 750
  | r32 : Tariff51 64 9 auxSpecE45 ⟨1775,3000,1,2853,4775,1838,162,0,0,882,-415,10717,0,7084,147⟩ 209
  | r33 : Tariff51 64 2 (dSpec47 2) ⟨2321,3000,1889,1185,2907,422,15,39,0,0,6413,5390,0,4012,12⟩ 28
  | r34 : Tariff51 128 9 auxSpecE45 ⟨1830,3000,1,2846,1800,1775,179,0,0,856,3032,9802,0,0,142⟩ 167
  | r35 : Tariff51 128 9 auxSpecE45 ⟨1831,3000,0,2851,4831,1813,169,0,0,870,1831,30000,16306,1707,145⟩ 168
  | r36 : Tariff51 128 0 (dSpec47 0) ⟨100,3000,444,1518,3098,292,81,174,0,0,555,30000,14493,529,8⟩ 366
  | r37 : Tariff51 128 3 (dSpec47 3) ⟨23,3000,745,1158,3023,397,0,50,0,0,4662,30000,13562,4630,12⟩ 366

variable {t u : ℤ} {d : Spec} {P : Weight} {Q : ℤ}

private theorem nearPE51 (p : Tariff51 t u d P Q) :
  ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c)) →
    K=r-w → 3*w≤2*r+3*i-4*v → (16∣ H ∧ (v=1 → 2≤ r ∧ e=1)) → 0≤ L → -H≤ xT →
    Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
    := by
  intro K r w G e v i a H c L xT yT b z q rg b0 bi so src hz g kw wr ev lp xp hn
  obtain ⟨M,hm,ml,mx,big,y0,y1⟩ := hn
  obtain ⟨re,ri,rv,rr⟩ := numNear50 q src wr ev
  rcases q with ⟨hh,hc,hl,hx,he,hi,hv,hr,ha,hk,hs,hv1,he1,hp⟩
  have ie : i+v≤ e := by
    clear * - he hi hv src ev
    by_cases h:v=1
    · have := ev.2 h; omega
    by_cases h:i=1
    · have := src h; omega
    omega
  have rw1 : w+e+v≤ r+i := by clear * - re wr he hi hv; omega
  have rv1 : e+2*v≤ r := by clear * - re rv hp he hv hi; omega
  rcases g with g|g
  · obtain h|h|h|h := y1 g
    · rcases hm with hm|hm <;> cases p <;> simp only [Weight.localPrice,dSpec47,auxSpecE45] at h ⊢ <;> linarith
    · rcases hm with hm|hm <;> cases p <;> simp only [Weight.localPrice,dSpec47,auxSpecE45] at h ⊢ <;> linarith
    · have rh : H≤2*(r+i) := by rcases hm with hm|hm <;> linarith
      have eh : H+2*e≤2*r+4*i := by
        obtain ⟨l,ll⟩ := ev.1
        clear * - ll hp rh he hi
        omega
      cases p <;> simp only [Weight.localPrice,dSpec47,auxSpecE45] at h ⊢ <;> linarith
    · cases p <;> simp only [Weight.localPrice,dSpec47,auxSpecE45] at h ⊢ <;> linarith
  · have h := y0 (by omega)
    have mg : M≤4*G-H ∨ 4*G≤ L ∧ 4*G≤ M := or_iff_not_imp_left.mpr fun a => big (lt_of_not_ge a)
    rcases hm with hm|hm <;> rcases g with g|g <;> rcases mg with m|m <;>
      cases p <;> simp only [Weight.localPrice,dSpec47,auxSpecE45] at h ⊢ <;> linarith

private theorem farPE51 (p : Tariff51 t u d P Q) :
  ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
    16∣ H → H≤ G → w≤ r → (2*G-i≤ r ∨ 2*G+a≤ w+r) →
    (4*(K-r+w)≤ H ∨ (4*(K-r+w)=2*H ∧ 0≤ L) ∨ 3*H≤4*(K-r+w)) →
    (if u=9 then -6*H≤ yT else
      (K-r+w<0 → a+2*G≤ K+2*w ∨ 2*G+r-i≤2*K+2*w) ∧ FarED47 u H (K-r+w) yT) →
    0≤ P.localPrice K r w G e c L xT yT z v i b e := by
  intro K r w G e v i a H c L xT yT b z q rg b0 bi so src sv hz ev hg hw cas par cost
  obtain ⟨va,res,rG,re⟩ := numFar50 q b0 bi so ev hg hw cas
  rcases q with ⟨hh,hc,hl,hx,he,hi,hv,hr,ha,hk,hs,hv1,he1,hp⟩
  have rv : G+v≤ r := by clear * - va hi hv cas hw hh hg; omega
  have ie : i+v≤ e := by
    clear * - he hi hv src sv
    by_cases h:v=1
    · have := sv h; omega
    by_cases h:i=1
    · have := src h; omega
    omega
  cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43,FarED47] at rg cost
  all_goals
    try have hi0 : 512≤ H := by clear * - rg; omega
    try
      obtain ⟨hf,y|y⟩ := cost
      · have h := hf (by clear * - hh y; omega)
        rcases h with h|h <;> rcases cas with c0|c0 <;> linarith
    rcases cas with c0|c0
    · linarith
    rcases par with pa|pa|pa <;> linarith

private theorem zeroPE51 (p : Tariff51 t u d P Q) :
  ∀ {K r w e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H 0 c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
    H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0 ∧ 2≤ r ∧ w≤0 ∧ (w<0 → 1-w≤ K)) →
    (if u=9 then Point39.Zero d H (K-r+w) z L xT yT else ZeroED47 u H (K-r+w) L xT yT) → ∀ρ:ℤ,0≤ρ → 8*K-4*w-34-31*i≤ρ → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
    := by
  intro K r w e v i a H c L xT yT b z q rg b0 bi so src hz _ md hw gap hn vv cost ρ qn qh
  obtain ⟨re,rw1,vk,vw⟩ := numZero50 q hw gap hn vv
  rcases q with ⟨hh,hc,hl,hx,he,hi,hv,hr,ha,hk,hs,hv1,he1,hp⟩
  have ie : e+i+v≤1 := by
    clear * - he hi hv src vv
    by_cases h:v=1
    · have := vv h; omega
    by_cases h:i=1
    · have := src h; omega
    omega
  have vw1 : v-i≤ K+w := by
    clear * - vk hi hv hn vv vw
    by_cases h:v=1
    · have := vv h; omega
    omega
  have even : (K-r+w)%2=0 → e+2*v-i≤ K ∧ e+v≤ K+w := by
    intro h
    clear * - vk vw1 ie hp h he hi hv so b0
    by_cases h:v=1 <;> by_cases j:i=1 <;> omega
  have orig : K-r+w=0 → e+2*v-i+b≤ K := by
    intro h
    have := even (by rw [h]; decide)
    clear * - this h hr ie he hi hv bi b0 so
    omega
  cases p <;> simp only [Weight.localPrice] <;>
    norm_num [Range43,Point39.Zero,auxSpecE45,ZeroED47,oneED47] at rg cost
  all_goals
    try have hi0 : 512≤ H := by clear * - rg; omega
    repeat' (refine Or.elim cost ?_ ?_ <;> clear cost <;> intro cost)
  all_goals
    try have e0 := even (by clear * - cost md; omega)
    try have o0 := orig (by clear * - cost; omega)
    linarith

private theorem cutS51 {s a e i v b : ℤ} (he:0≤ e ∧ e≤1) (hi:0≤ i) (hv:0≤ v ∧ i+v≤1)
    (b0:0≤ b) (bi:b≤ i) (ie:i+v≤ e) (va:v=1 → a=1) (ha:0≤ a) (hs:0≤ s) :
    ((s+3*a-3*i+4*v+b-5*e)%10=0 → 0+5*e+3*i-1*b+6*v≤ s+3*a ∧ 0+5*e+1*i-2*b+12*v≤2*s+a) ∧
    ((s+3*a-3*i+4*v+b-5*e)%10=2 → 2+5*e-7*i+9*b-4*v≤ s+3*a ∧ 4-4*i+3*b-3*v≤2*s+a) ∧
    ((s+3*a-3*i+4*v+b-5*e)%10=4 → 4+5*e-7*i-1*b-4*v≤ s+3*a ∧ 3+1*i-2*b+2*v≤2*s+a) ∧
    ((s+3*a-3*i+4*v+b-5*e)%10=6 → 6-5*e+3*i-1*b+6*v≤ s+3*a ∧ 2+1*i-2*b+7*v≤2*s+a) ∧
    ((s+3*a-3*i+4*v+b-5*e)%10=8 → 8-5*e+3*i-1*b+6*v≤ s+3*a ∧ 6-5*e+1*i+3*b+12*v≤2*s+a) := by
  have opt := numOpt50 he hi hv b0 bi ie va
  clear he hi hv b0 bi ie va
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro hm <;> rcases opt with h|h|h|h|h <;>
    omega

private theorem cutY51 {y a e i v : ℤ} (he:0≤ e ∧ e≤1) (hi:0≤ i) (hv:0≤ v ∧ i+v≤1)
    (ie:i+v≤ e) (va:v=1 → a=1) (ha:0≤ a) (hy:a-i+4*v≤ y) (hh:5*a+2*e-5*i-2≤3*y) :
    ((y-3*e)%6=2 → 2+3*e-6*i≤ y ∧ 1+e-3*i+2*v≤ y-a ∧
       1-3*i+6*v≤2*y-3*a ∧ -2+2*e-5*i+10*v≤3*y-5*a) ∧
    ((y-3*e)%6=4 → 4-3*e+6*v≤ y ∧ 2-e-i+5*v≤ y-a ∧
       2-3*i+9*v≤2*y-3*a ∧ -2+2*e-5*i+16*v≤3*y-5*a) := by
  have opt := numOpt50 he hi hv hi (le_refl i) ie va
  clear he hi hv ie va
  constructor <;> intro hm <;> rcases opt with h|h|h|h|h <;>
    omega

private theorem mainPE51 (p : Tariff51 t u d P Q) :
  ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c)) →
    r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
    (2*H≤ G → d.rest*H≤ yT) →
    (G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤ L) ∨ 11*H≤4*(K-r+w)) →
    (G=3*H → (4*(K-r+w)≤15*H ∧ (4*(K-r+w)≤14*H ∨ 4*(K-r+w)=15*H)) ∨ (4*(K-r+w)=16*H ∧ 0≤ L ∧ -H≤ xT) ∨ 17*H≤4*(K-r+w)) →
    (G=H → Main d H (K-r+w) L xT yT) →
    (u≠9 → G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ (-84+6*u)*H≤ yT) ∨ 8*H≤4*(K-r+w)) →
    ∀ρ:ℤ,0≤ρ → 8*K-4*w-34-31*i≤ρ → 0≤ P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
    := by
  intro K r w G e v i a H c L xT yT b z q rg b0 bi so src sv hz g hw wr hr2 h5 rest two three main sev ρ qn qh
  let s := 2*K-w+3*i-4*v-b
  let y := 3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩ := numMain50 q b0 bi so src sv wr hr2 h5 s y rfl rfl
  rcases q with ⟨hh,hc,hl,hx,he,hi,hv,hr,ha,hk,hs,hv1,he1,hp⟩
  have av : v≤ a := by clear * - hi hv ha va; by_cases h:v=1 <;> omega
  obtain ⟨s0,s2,s4,s6,s8⟩ := cutS51 he hi hv b0 bi ie va ha hs0
  obtain ⟨y2,y4⟩ := cutY51 he hi hv ie va ha hy hy'
  unfold s at s0 s2 s4 s6 s8 hs0 ext
  unfold y at y2 y4 hy hy3 hy'
  clear hv1 he1 src sv sy py yi va s y
  cases g
  case' inl g =>
    have cost := main g
    have sp : 7*H≤4*(K-r+w) → u=9 ∨
        (4*(K-r+w)=7*H ∧ (-84+6*u)*H≤ yT) ∨ 8*H≤4*(K-r+w) :=
      fun h => or_iff_not_imp_left.mpr (fun hn => sev hn g h)
    clear main rest two three sev
    cases p <;> simp only [Weight.localPrice] <;> norm_num [Main,dSpec47,auxSpecE45] at cost
    all_goals
      rcases cost with h|h|h|h|h|h|h|h
      rotate_left 7
      obtain j|j|j := sp h.1
      norm_num at j
  case' inr g =>
    have cost := rest (by omega)
    clear rest main sev
    rcases g with g|g|g
    rcases two g.1 with h|h|h
    rotate_left 3
    rcases three g.1 with ⟨_,h|h⟩|h|h
    rotate_left 4
    have h := hh
    all_goals
      cases p <;> simp only [Weight.localPrice,dSpec47,auxSpecE45] at cost ⊢
  all_goals
    norm_num [Range43] at rg
    try have high : 512≤ H := by clear * - rg; omega
    try linarith
  all_goals
    try (have gap : H=512 ∨ 1024≤ H := (by exact rg); rcases gap with rg|rg)
  all_goals
    first
    | linarith
    | have z0 := s0 (by clear * - hp g h wr rg; omega); linarith
    | have z0 := s2 (by clear * - hp g h wr rg; omega); linarith
    | have z0 := s4 (by clear * - hp g h wr rg; omega); linarith
    | have z0 := s6 (by clear * - hp g h wr rg; omega); linarith
    | have z0 := s8 (by clear * - hp g h wr rg; omega); linarith
    | have z0 := y2 (by clear * - hp g rg; omega); linarith
    | have z0 := y4 (by clear * - hp g rg; omega); linarith

private theorem tariffD51 (p : Tariff51 t u d P Q) (ne:u≠9) : ValidD50 t u d P Q := by
  refine ⟨?_,?_,nearPE51 p,?_⟩
  · simpa only [ite_eq_right ne] using @zeroPE51 t u d P Q p
  · intro K r w G e v i a H c L xT yT b z q rg b0 bi so src sv hz ev hg hw cas par hf h
    exact farPE51 p q rg b0 bi so src sv hz ev hg hw cas par (by rw [ite_eq_right ne]; exact ⟨hf,h⟩)
  · intro K r w G e v i a H c L xT yT b z q rg b0 bi so src sv hz g hw wr hr2 h5 rest two three main sev
    exact mainPE51 p q rg b0 bi so src sv hz g hw wr hr2 h5 rest two three main (fun _ => sev)

private theorem tariffE51 (p : Tariff51 t 9 auxSpecE45 P Q) : ValidE50 t auxSpecE45 P Q := by
  refine ⟨?_,?_,nearPE51 p,?_⟩
  · exact @zeroPE51 t 9 auxSpecE45 P Q p
  · intro K r w G e v i a H c L xT yT b z q rg b0 bi so src sv hz ev hg hw cas par h
    exact farPE51 p q rg b0 bi so src sv hz ev hg hw cas par (by simpa [auxSpecE45] using h)
  · intro K r w G e v i a H c L xT yT b z q rg b0 bi so src sv hz g hw wr hr2 h5 rest two three main
    exact mainPE51 p q rg b0 bi so src sv hz g hw wr hr2 h5 rest two three main (fun h => (h rfl).elim)

theorem Point39.validRate51_18 : ValidD50 0 3 (dSpec47 3) ⟨3,3003,730,1144,2994,369,4,13,0,0,3269,30006,29741,3487,13⟩ 333 := tariffD51 .r18 (by decide)
theorem Point39.validRate51_19 : ValidE50 256 auxSpecE45 ⟨22,3003,0,1875,3013,342,172,217,0,216,-13099,30006,18853,9997,36⟩ 413 := tariffE51 .r19
theorem Point39.validRate51_20 : ValidE50 0 auxSpecE45 ⟨1,3000,560,1300,3000,270,70,340,0,0,-30000,30000,26716,67,0⟩ 610 := tariffE51 .r20
theorem Point39.validRate51_21 : ValidD50 256 0 (dSpec47 0) ⟨0,3000,450,1453,3000,279,64,175,0,0,3185,30000,26735,937,8⟩ 481 := tariffD51 .r21 (by decide)
theorem Point39.validRate51_22 : ValidD50 0 0 (dSpec47 0) ⟨1,3001,470,1429,2998,286,56,178,0,0,1115,30002,29474,0,8⟩ 360 := tariffD51 .r22 (by decide)
theorem Point39.validRate51_23 : ValidD50 256 3 (dSpec47 3) ⟨0,3000,726,1154,3000,368,11,6,0,0,1580,30000,25006,1026,13⟩ 348 := tariffD51 .r23 (by decide)
theorem Point39.validRate51_29 : ValidD50 32 3 (dSpec47 3) ⟨2560,3000,2032,1280,5243,596,62,64,0,0,11104,4608,16,10771,10⟩ 0 := tariffD51 .r29 (by decide)
theorem Point39.validRate51_30 : ValidE50 32 auxSpecE45 ⟨3001,3000,662,2859,6001,1763,186,0,0,846,9179,10458,6705,8248,141⟩ 0 := tariffE51 .r30
theorem Point39.validRate51_31 : ValidE50 64 auxSpecE45 ⟨8,3000,0,1934,3008,662,104,201,0,366,-30000,29350,0,5912,61⟩ 750 := tariffE51 .r31
theorem Point39.validRate51_32 : ValidE50 64 auxSpecE45 ⟨1775,3000,1,2853,4775,1838,162,0,0,882,-415,10717,0,7084,147⟩ 209 := tariffE51 .r32
theorem Point39.validRate51_33 : ValidD50 64 2 (dSpec47 2) ⟨2321,3000,1889,1185,2907,422,15,39,0,0,6413,5390,0,4012,12⟩ 28 := tariffD51 .r33 (by decide)
theorem Point39.validRate51_34 : ValidE50 128 auxSpecE45 ⟨1830,3000,1,2846,1800,1775,179,0,0,856,3032,9802,0,0,142⟩ 167 := tariffE51 .r34
theorem Point39.validRate51_35 : ValidE50 128 auxSpecE45 ⟨1831,3000,0,2851,4831,1813,169,0,0,870,1831,30000,16306,1707,145⟩ 168 := tariffE51 .r35
theorem Point39.validRate51_36 : ValidD50 128 0 (dSpec47 0) ⟨100,3000,444,1518,3098,292,81,174,0,0,555,30000,14493,529,8⟩ 366 := tariffD51 .r36 (by decide)
theorem Point39.validRate51_37 : ValidD50 128 3 (dSpec47 3) ⟨23,3000,745,1158,3023,397,0,50,0,0,4662,30000,13562,4630,12⟩ 366 := tariffD51 .r37 (by decide)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
