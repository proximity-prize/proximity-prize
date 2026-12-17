import ProximityPrize.SubmissionBinaryLower.PriceFacts50
import ProximityPrize.SubmissionBinaryLower.GroupOfP45256Two
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 45000000
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39

private inductive PR51 : ℤ → Weight → ℤ → Prop where
  | r24 : PR51 0 ⟨231,3003,-226,2222,3222,954,158,1,0,0,-13392,30006,29449,3323,53⟩ 313
  | r25 : PR51 128 ⟨242,3000,-240,2215,3242,913,163,11,0,0,6188,10978,0,0,51⟩ 356
  | r26 : PR51 256 ⟨222,3000,-221,2220,3222,936,165,0,0,0,-4966,8206,0,221,52⟩ 321
  | r38 : PR51 32 ⟨2427,3000,980,2262,5242,810,228,0,0,0,5709,4247,0,10435,45⟩ 28
  | r39 : PR51 64 ⟨2064,3000,761,2200,5063,972,145,0,0,0,2238,6218,0,6986,54⟩ 79

private theorem priceP51 {t Q:ℤ} {u:Weight} (p:PR51 t u Q):ValidP50 t pSpec45 u Q:=by
  constructor
  · intro K r w e v i a H c L xT yT b z q rg bn bi so src hz _ mo hw gap hn hv3 cost R qn qh
    obtain ⟨re,rw,vk,vw⟩:=numZero50 q hw gap hn hv3
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have ie:e+i+v≤1:=by
      clear * - he hi hv src hv3
      by_cases h:v=1
      · have:=hv3 h; omega
      by_cases h:i=1
      · have:=src h; omega
      omega
    have vw1:v-i≤K+w:=by
      clear * - vk hi hv hn hv3 vw
      by_cases h:v=1
      · have:=hv3 h; omega
      omega
    have parity:(K-r+w)%2=0 → e+2*v-i≤K ∧ e+v≤K+w:=by
      intro h
      clear * - vk vw1 ie hp h he hi hv so bn
      by_cases vv:v=1 <;> by_cases ix:i=1 <;> omega
    have orig:K-r+w=0 → e+2*v-i+b≤K:=by
      intro h
      have:=parity (by rw [h];decide)
      clear * - this h hr ie he hi hv bi bn so
      omega
    unfold ZeroP45 at cost
    cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg
    all_goals
      try have hh:512≤H:=by clear * - rg;omega
      rcases cost with h|h|⟨h|h,y⟩
      · have:=orig h.1
        linarith
      · have ii:i=0∨i=1:=by clear * - hi hv;omega
        first | linarith | (rcases ii with h0|h0 <;> linarith)
      · have par:=parity (by clear * - h mo;omega)
        have ev:e+2*v≤K+w:=by
          clear * - h mo hp par hi hv he ie
          by_cases vv:v=1 <;> omega
        linarith
      · linarith
  · intro K r w G e v i a H c L xT yT b z q rg bn bi so src sv hz d hg hw hcse pt hf hy
    obtain ⟨va,rs,rG,re⟩:=numFar50 q bn bi so d hg hw hcse
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    have rv:G+v≤r:=by clear * - va hi hv hcse hw hH hg;omega
    have ie:i+v≤e:=by
      clear * - he hi hv src sv
      by_cases h:v=1
      · have:=sv h;omega
      by_cases h:i=1
      · have:=src h;omega
      omega
    unfold FarP45 at hy
    cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg
    all_goals
      try have hh:512≤H:=by clear * - rg;omega
      rcases hy with h|h
      · specialize hf (by clear * - h hH;omega)
        rcases hf with f|f <;> rcases hcse with g|g <;> linarith
      · rcases hcse with g|g
        · linarith
        rcases pt with f|f|f <;> linarith
  · intro K r w G e v i a H c L xT yT b z q rg bn bi so src hz hg kw hs3 hv3 l0 x0 hn
    obtain ⟨re,ri,rv,w1⟩:=numNear50 q src hs3 hv3
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Near,pSpec45] at hn
    obtain ⟨M,hm,ml,mx,hiM,y0,y1⟩:=hn
    have wr:3*w≤2*r+3*i-4*v-b:=by clear * - kw so;omega
    have ve:i+v≤e:=by
      have vp:=hv3.2
      clear * - hi hv he vp src
      by_cases h:v=1
      · have:=vp h;omega
      by_cases h:i=1
      · have:=src h;omega
      omega
    have wr1:w+e+v≤r+i:=by clear * - re hs3 he hi hv;omega
    have rv1:e+2*v≤r:=by clear * - re rv hp he hv hi;omega
    cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg
    all_goals
      try have hh:512≤H:=by clear * - rg;omega
      rcases hg with h|h
      · obtain u|u|u|u:=y1 h
        · rcases hm with m|m <;> linarith
        · rcases hm with m|m <;> linarith
        · have rh:H≤2*(r+i):=by rcases hm with m|m <;> linarith
          have eh:H+2*e≤2*r+4*i:=by
            obtain ⟨l,ll⟩:=hv3.1
            clear * - ll hp rh he hi
            omega
          linarith
        · linarith
      · have:=y0 (by clear * - h hH;omega)
        have mg:M≤4*G-H ∨ 4*G≤L ∧ 4*G≤M:=or_iff_not_imp_left.mpr fun a => hiM (lt_of_not_ge a)
        rcases hm with m|m <;> rcases h with g|g <;> rcases mg with u|u <;> linarith
  · intro K r w G e v i a H c L xT yT b z q rg bn bi so src sv hz hg hw we wu wp hy t2 t3 t1 t7 R qn qh
    -- For G = H and j = 3,5,6 the main buckets fix 4*(K-r+w) = j*H.
    -- For j = 3,5 use 5*r = s+3*a-3*i+4*v+b+(12-j)*H/2 and r ≡ e mod 2.
    -- For j = 6 substitute the lower bound on R and use y ≡ -2*H mod 3.
    let s:=2*K-w+3*i-4*v-b
    let y:=3*r-2*G
    obtain ⟨s0,yl,y5,py,y3,ext,va,sy,yi,ie⟩:=numMain50 q bn bi so src sv we wu wp s y rfl rfl
    rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
    simp only [Main,pSpec45] at t1 hy
    have cs:=numOpt50 he hi hv bn bi ie va
    have yt:3*(a-i)+e≤2*(3*r-2*G):=y3
    have ex:e+b≤2*K-w+3*i-4*v-b+a+i:=ext
    rcases hg with h|h
    · specialize t1 h
      specialize t7 h
      rcases t1 with u0|u1|u2|u3|u4|u5|u6|u7
      · cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg <;> linarith
      · cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg <;> linarith
      · cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg <;> linarith
      · cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg
        · have hh:512≤H:=by clear * - rg;omega
          linarith
        · have mo:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
            unfold s
            clear * - rg hp h we u3
            omega
          have cut:0≤12976*s+38888*a+682*H-64840*e-71856*v+180632*i+12976*b:=by
            clear * - rg mo ha s0 cs
            clear_value s
            rcases cs with q|q|q|q|q <;> omega
          unfold s at cut
          linarith
        · have mo:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
            unfold s
            clear * - rg hp h we u3
            omega
          have cut:0≤12892*s+38656*a+84*H-60020*e+150888*v+125444*i+12892*b:=by
            clear * - rg mo ha s0 cs
            clear_value s
            rcases cs with q|q|q|q|q <;> omega
          unfold s at cut
          linarith
        · have mo:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
            unfold s
            clear * - rg hp h we u3
            omega
          have cut:0≤35336*s+37868*a-2363*H+103860*e+27164*v-21068*i+35336*b:=by
            clear * - rg mo ha s0 cs
            clear_value s
            rcases cs with q|q|q|q|q <;> first | omega | (rcases numA7 ha with z|z|z|z|z|z|z|z <;> omega)
          unfold s at cut
          linarith
        · have mo:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
            unfold s
            clear * - rg hp h we u3
            omega
          have cut:0≤31556*s+38168*a-978*H+38460*e+81464*v+29692*i+31556*b:=by
            clear * - rg mo ha s0 cs
            clear_value s
            rcases cs with q|q|q|q|q <;> first | omega | (rcases numA7 ha with z|z|z|z|z|z|z|z <;> omega)
          unfold s at cut
          linarith
      · cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg <;> linarith
      · cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg
        · have hh:512≤H:=by clear * - rg;omega
          linarith
        · have mo:(s+3*a-3*i+4*v+b+8-5*e)%10=0:=by
            unfold s
            clear * - rg hp h we u5
            omega
          have cut:0≤12976*s+38888*a+766*H-64840*e-71856*v+180632*i+12976*b:=by
            clear * - rg mo ha s0 cs
            clear_value s
            rcases cs with q|q|q|q|q <;> omega
          unfold s at cut
          linarith
        · have mo:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
            unfold s
            clear * - rg hp h we u5
            omega
          have cut:0≤12892*s+38656*a-188*H-60020*e+150888*v+125444*i+12892*b:=by
            clear * - rg mo ha s0 cs
            clear_value s
            rcases cs with q|q|q|q|q <;> omega
          unfold s at cut
          linarith
        · have mo:(s+3*a-3*i+4*v+b+2-5*e)%10=0:=by
            unfold s
            clear * - rg hp h we u5
            omega
          have cut:0≤35336*s+37868*a-4429*H+103860*e+27164*v-21068*i+35336*b:=by
            clear * - rg mo ha s0 cs
            clear_value s
            rcases cs with q|q|q|q|q <;> first | omega | (rcases numA7 ha with z|z|z|z|z|z|z|z <;> omega)
          unfold s at cut
          linarith
        · have mo:(s+3*a-3*i+4*v+b+4-5*e)%10=0:=by
            unfold s
            clear * - rg hp h we u5
            omega
          have cut:0≤31556*s+38168*a-1094*H+38460*e+81464*v+29692*i+31556*b:=by
            clear * - rg mo ha s0 cs
            clear_value s
            rcases cs with q|q|q|q|q <;> first | omega | (rcases numA7 ha with z|z|z|z|z|z|z|z <;> omega)
          unfold s at cut
          linarith
      · cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg
        · have hh:512≤H:=by clear * - rg;omega
          linarith
        · have cut:0≤20728*y-25644*a+884*H-19452*e-37128*v-348*i-72624:=by
            have mo:(y+256)%3=0:=by clear * - rg yi h;omega
            clear * - rg mo ha yl y3 y5 py cs
            clear_value y
            rcases cs with q|q|q|q|q <;> omega
          unfold y at cut
          linarith
        · have cut:0≤19286*y-23118*a+382*H-18006*e+29796*v-10470*i-65484:=by
            have mo:(y+512)%3=0:=by clear * - rg yi h;omega
            clear * - rg mo ha yl y3 y5 py cs
            clear_value y
            rcases cs with q|q|q|q|q <;> first | omega | (rcases numA7 ha with z|z|z|z|z|z|z|z <;> omega)
          unfold y at cut
          linarith
        · have cut:0≤18788*y-22458*a-293*H+31158*e-34254*v+20274*i-5712:=by
            have mo:(y+64)%3=0:=by clear * - rg yi h;omega
            clear * - rg mo ha yl y3 y5 py cs
            clear_value y
            rcases cs with q|q|q|q|q <;> first | omega | (rcases numA7 ha with z|z|z|z|z|z|z|z <;> omega)
          unfold y at cut
          linarith
        · have cut:0≤18938*y-22638*a-224*H+11538*e-13428*v+22614*i-16116:=by
            have mo:(y+128)%3=0:=by clear * - rg yi h;omega
            clear * - rg mo ha yl y3 y5 py cs
            clear_value y
            rcases cs with q|q|q|q|q <;> first | omega | (rcases numA7 ha with z|z|z|z|z|z|z|z <;> omega)
          unfold y at cut
          linarith
      · specialize t7 u7.1
        cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg
        all_goals
          try have hh:512≤H:=by clear * - rg;omega
          rcases t7 with g|g <;> linarith
    · specialize hy (by clear * - h hH;omega)
      cases p <;> simp only [Weight.localPrice] <;> norm_num [Range43] at rg
      all_goals
        try have hh:512≤H:=by clear * - rg;omega
        rcases h with g|g|g
        · rcases t2 g.1 with m|m|m <;> linarith
        · rcases t3 g.1 with m|m|m <;> linarith
        · linarith

theorem Point39.validRate51_24 : ValidP50 0 pSpec45 ⟨231,3003,-226,2222,3222,954,158,1,0,0,-13392,30006,29449,3323,53⟩ 313:=priceP51 .r24
theorem Point39.validRate51_25 : ValidP50 128 pSpec45 ⟨242,3000,-240,2215,3242,913,163,11,0,0,6188,10978,0,0,51⟩ 356:=priceP51 .r25
theorem Point39.validRate51_26 : ValidP50 256 pSpec45 ⟨222,3000,-221,2220,3222,936,165,0,0,0,-4966,8206,0,221,52⟩ 321:=priceP51 .r26
theorem Point39.validRate51_38 : ValidP50 32 pSpec45 ⟨2427,3000,980,2262,5242,810,228,0,0,0,5709,4247,0,10435,45⟩ 28:=priceP51 .r38
theorem Point39.validRate51_39 : ValidP50 64 pSpec45 ⟨2064,3000,761,2200,5063,972,145,0,0,0,2238,6218,0,6986,54⟩ 79:=priceP51 .r39

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
