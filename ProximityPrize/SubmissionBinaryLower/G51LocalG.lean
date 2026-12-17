import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
import ProximityPrize.SubmissionBinaryLower.PriceFacts50
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Point39
set_option maxHeartbeats 260000000
set_option maxRecDepth 7500
set_option Elab.async false
variable {K r w G e v i a H c L xT b:ℤ}

private theorem iv51 (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤ v∧i+v≤1)
    (src:i=1→e=1) (sv:v=1→e=1):i+v≤e:=by
  by_cases hh:v=1
  · have:=sv hh;omega
  by_cases hh:i=1
  · have:=src hh;omega
  omega

private theorem z51 (q:Point6435 K r w e v i a H 0 c L xT)
    (src:i=1→e=0) (hn:w<0→ -w≤K)
    (hv3:v=1→e=0∧2≤r∧w≤0∧(w<0→1-w≤K)):
    i+v+e≤1∧K+w≥v-i:=by
  rcases q with ⟨_,_,_,_,he,hi,hv,_,_,hK,_,hv1,_⟩
  by_cases vv:v=1
  · have:=hv3 vv
    have x:=hv1 vv
    by_cases h:w<0
    · have:=this.2.2.2 h;omega
    omega
  by_cases ii:i=1
  · have:=src ii;omega
  omega

private theorem n51 (q:Point6435 K r w e v i a H G c L xT)
    (hs3:3*w≤2*r+3*i-4*v) (hv3:16∣H∧(v=1→2≤r∧e=1)):
    r≥e+2*v∧w≤r-2*v-e+i:=by
  rcases q with ⟨_,_,_,_,he,hi,hv,hr,_,_,_,_,_,hp⟩
  by_cases vv:v=1
  · have:=hv3.2 vv;omega
  omega

private theorem w1_51 {y:ℤ} (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤ v∧i+v≤1)
    (ha:0≤a) (ie:i+v≤e) (va:v=1→a=1)
    (hy:a-i+4*v≤y) (hy':5*a+2*e-5*i-2≤3*y) (hy3:3*(a-i)+e≤2*y)
    (hm:(y-3*e-2)%6=0) :
    y-a≥1+e-3*i+2*v ∧ 2*y-3*a≥1-3*i+6*v:=by
  by_cases h:v=1
  · have:=va h;omega
  rcases numA7 ha with d|d|d|d|d|d|d|d <;> by_cases ii:i=1 <;> by_cases ee:e=1 <;> omega

private theorem w2_51 {y:ℤ} (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤ v∧i+v≤1)
    (ha:0≤a) (ie:i+v≤e) (va:v=1→a=1)
    (hy:a-i+4*v≤y) (hy':5*a+2*e-5*i-2≤3*y) (hy3:3*(a-i)+e≤2*y)
    (hm:(y-3*e-4)%6=0) :
    y-a≥2-e-i+5*v ∧ 2*y-3*a≥2-3*i+9*v:=by
  by_cases h:v=1
  · have:=va h;omega
  rcases numA7 ha with d|d|d|d|d|d|d|d <;> by_cases ii:i=1 <;> by_cases ee:e=1 <;> omega

private theorem u2_51 {s:ℤ} (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤ v∧i+v≤1)
    (b0:0≤b) (bi:b≤ i) (ie:i+v≤e) (hs:0≤s) (av:v≤a)
    (hm:(s+3*a-3*i+4*v+b-5*e-2)%10=0):
    1*s+1*a≥2+1*e-3*i+3*b-2*v ∧ 3*s+2*a≥6+1*e-7*i+6*b-5*v:=by
  have ha:0≤a:=by omega
  have opt:(v=1∧e=1∧i=0∧b=0)∨(v=0∧e=1∧i=1∧b=1)∨(v=0∧e=1∧i=1∧b=0)∨(v=0∧e=1∧i=0∧b=0)∨(v=0∧e=0∧i=0∧b=0):=by omega
  rcases opt with t|t|t|t|t <;> rcases numA7 ha with d|d|d|d|d|d|d|d <;> omega

private theorem u4_51 {s:ℤ} (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤ v∧i+v≤1)
    (b0:0≤b) (bi:b≤ i) (ie:i+v≤e) (hs:0≤s) (av:v≤a)
    (hm:(s+3*a-3*i+4*v+b-5*e-4)%10=0):
    1*s+1*a≥2+1*e-1*i-1*b+0*v ∧ 1*s+3*a≥4+5*e-7*i-1*b-4*v ∧ 3*s+2*a≥5+1*e+0*i-3*b+2*v:=by
  have ha:0≤a:=by omega
  have opt:(v=1∧e=1∧i=0∧b=0)∨(v=0∧e=1∧i=1∧b=1)∨(v=0∧e=1∧i=1∧b=0)∨(v=0∧e=1∧i=0∧b=0)∨(v=0∧e=0∧i=0∧b=0):=by omega
  rcases opt with t|t|t|t|t <;> rcases numA7 ha with d|d|d|d|d|d|d|d <;> omega

private theorem u6_51 {s:ℤ} (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤ v∧i+v≤1)
    (b0:0≤b) (bi:b≤ i) (ie:i+v≤e) (hs:0≤s) (av:v≤a)
    (hm:(s+3*a-3*i+4*v+b-5*e-6)%10=0):
    1*s+1*a≥2-1*e+1*i-1*b+2*v ∧ 3*s+2*a≥4-1*e+2*i-3*b+4*v:=by
  have ha:0≤a:=by omega
  have opt:(v=1∧e=1∧i=0∧b=0)∨(v=0∧e=1∧i=1∧b=1)∨(v=0∧e=1∧i=1∧b=0)∨(v=0∧e=1∧i=0∧b=0)∨(v=0∧e=0∧i=0∧b=0):=by omega
  rcases opt with t|t|t|t|t <;> rcases numA7 ha with d|d|d|d|d|d|d|d <;> omega

private theorem u8_51 {s:ℤ} (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤ v∧i+v≤1)
    (b0:0≤b) (bi:b≤ i) (ie:i+v≤e) (hs:0≤s) (av:v≤a)
    (hm:(s+3*a-3*i+4*v+b-5*e-8)%10=0):
    1*s+1*a≥4-3*e+1*i+1*b+2*v ∧ 1*s+3*a≥8-5*e+3*i-1*b+6*v ∧ 3*s+2*a≥10-8*e+2*i+4*b+4*v:=by
  have ha:0≤a:=by omega
  have opt:(v=1∧e=1∧i=0∧b=0)∨(v=0∧e=1∧i=1∧b=1)∨(v=0∧e=1∧i=1∧b=0)∨(v=0∧e=1∧i=0∧b=0)∨(v=0∧e=0∧i=0∧b=0):=by omega
  rcases opt with t|t|t|t|t <;> rcases numA7 ha with d|d|d|d|d|d|d|d <;> omega

private theorem w0_51 {y:ℤ} (he:0≤e∧e≤1) (hi:0≤ i) (hv:0≤ v∧i+v≤1)
    (ha:0≤a) (ie:i+v≤e) (va:v=1→a=1)
    (hy:a-i+4*v≤y) (hy3:3*(a-i)+e≤2*y) :
    2*y-3*a≥e-3*i+6*v:=by
  by_cases h:v=1
  · have:=va h;omega
  omega

private theorem gBundle51 :
    Valid49 32 gSpec45 ⟨3769,5000,2331,2889,8740,456,378,0,0,0,17538,7628,0,17037,153⟩ 51 ∧
    Valid49 256 gSpec45 ⟨5715,8000,3610,4244,13715,303,413,0,0,0,16435,14867,0,12480,288⟩ 73 ∧
    Valid49 256 gSpec45 ⟨2045,3000,1296,1587,5045,101,156,0,0,0,6318,6351,0,0,107⟩ 39 ∧
    Valid49 256 gSpec45 ⟨5540,8000,3527,4241,13540,309,410,0,0,0,22827,13360,122,13861,289⟩ 97 ∧
    Valid49 256 gSpec45 ⟨5524,8000,3489,4235,13524,268,416,2,0,0,19045,30154,13138,17,285⟩ 96 ∧
    Valid49 512 gSpec45 ⟨2152,3000,1350,1600,5152,110,157,0,0,0,10304,4045,0,10220,108⟩ 27 ∧
    Valid49 0 gSpec45 ⟨2141,3000,1337,1593,5141,93,153,0,0,0,9942,4986,0,0,109⟩ 28 ∧
    Valid49 512 gSpec45 ⟨2114,3000,1331,1600,5114,110,157,0,0,0,5434,12174,8057,10182,108⟩ 32 ∧
    Valid49 1024 gSpec45 ⟨2063,3000,1310,1589,5063,104,152,0,0,0,8497,18362,13398,6505,109⟩ 37 ∧
    Valid49 32 gSpec45 ⟨4069,5000,2490,2790,9069,371,285,1,0,0,17231,6616,1,11600,183⟩ 2 ∧
    Valid49 32 gSpec45 ⟨3253,4000,1997,2223,7253,296,225,0,0,0,13389,7944,2600,9154,147⟩ 0 ∧
    Valid49 64 gSpec45 ⟨7440,10000,4812,5268,17440,640,486,1,0,0,23150,23600,8313,22612,369⟩ 71 ∧
    Valid49 128 gSpec45 ⟨7286,10000,4541,5390,17286,424,533,0,0,0,21188,41536,25013,21114,362⟩ 92 ∧
    Valid49 128 gSpec45 ⟨4522,6000,2809,3225,10522,259,318,0,0,0,12185,16192,6062,12135,217⟩ 32 ∧
    Valid49 128 gSpec45 ⟨6908,10000,4313,5423,16908,391,548,0,0,0,17977,31177,13731,17951,359⟩ 149 ∧
    Valid49 256 gSpec45 ⟨0,3000,616,1266,3000,314,42,213,0,0,6000,30000,30000,28597,51⟩ 581 ∧
    Valid49 256 gSpec45 ⟨2135,3000,1350,1593,5135,118,153,0,0,0,7536,6219,1640,6200,109⟩ 30 ∧
    Valid49 32 gSpec45 ⟨2356,3000,1464,1721,4603,289,227,1,0,0,10712,12566,8746,9951,90⟩ 0 ∧
    Valid49 64 gSpec45 ⟨2176,3000,1412,1584,5176,190,147,2,0,0,6980,6960,1996,6764,110⟩ 32 ∧
    Valid49 64 gSpec45 ⟨2149,3000,1338,1560,5149,72,144,4,0,0,6665,7120,656,1,108⟩ 32:=by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  all_goals
    constructor
    · intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp md hw gap hn hv3 cost ρ n0 n1
      have zj:=z51 q src hn hv3
      have zr:=numZero50 q hw gap hn hv3
      rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
      simp only [Weight.localPrice]
      norm_num [Range43] at range
      try
        have rg:H=512∨1024≤H:=range
        clear range
        rcases rg with range|range
      all_goals
        rcases cost with u|u|u|u|u
        · have rb:r-w≥e-i+b+2*v:=by clear * - u so bi hi hv b0 hr src he gap hv3 hw;by_cases vv:v=1 <;> by_cases ii:i=1 <;> omega
          linarith
        · rcases (show i=0∨i=1 by omega) with ii|ii <;> linarith
        all_goals linarith
    · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
      obtain ⟨va,residual,rG,re⟩:=numFar50 q b0 bi so evenH hG hw hcase
      rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
      simp only [Weight.localPrice]
      norm_num [Range43] at range
      try
        have rg:H=512∨1024≤H:=range
        clear range
        rcases rg with range|range
      all_goals
        have ie:=iv51 he hi hv src sv
        rcases hY with u|u|u|u|u
        · rcases hcase with zc|zc
          · have rd:r≥2*G+e-2*i:=by clear * - zc hG hp he hi hv;omega
            linarith
          linarith
        · rcases hcase with zc|zc
          · linarith
          rcases hstep with g|g
          · have av:v≤r+w-2*G:=by linarith
            first
            | have hh:= u2_51 he hi hv b0 bi ie (sub_nonneg.mpr so) av (by clear * - hp g u range;omega)
            | have hh:= u4_51 he hi hv b0 bi ie (sub_nonneg.mpr so) av (by clear * - hp g u range;omega)
            | have hh:= u6_51 he hi hv b0 bi ie (sub_nonneg.mpr so) av (by clear * - hp g u range;omega)
            | have hh:= u8_51 he hi hv b0 bi ie (sub_nonneg.mpr so) av (by clear * - hp g u range;omega)
            | have hh:e-i+b≤2*K-w+3*i-4*v-b+(r+w-2*G):=by
                  clear * - hp g u range evenH av so b0 bi he hi hv ie
                  obtain ⟨_,_⟩:=evenH
                  omega
            first | linarith | (
              have hcase:H=1024∨H=1040∨1056≤H:=by
                clear * - range evenH
                obtain ⟨l,hl⟩:=evenH
                omega
              rcases hcase with hx|hx|hx
              · have h8:=u8_51 he hi hv b0 bi ie (sub_nonneg.mpr so) av (by clear * - hp g u hx;omega)
                linarith
              · have h0:e-i+b+v≤2*K-w+3*i-4*v-b+(r+w-2*G):=by
                  clear * - hp g u hx av so b0 bi he hi hv ie hh
                  by_cases vv:v=1
                  · by_cases rr:r+w-2*G=1 <;> omega
                  omega
                linarith
              linarith)
          linarith
        · rcases parity with p|p|p <;> rcases hcase with zc|zc <;> linarith
        all_goals rcases hcase with zc|zc <;> linarith
    · intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
      have nr:=n51 q hs3 hv3
      rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
      simp only [Weight.localPrice]
      norm_num [Range43] at range
      try
        have rg:H=512∨1024≤H:=range
        clear range
        rcases rg with range|range
      all_goals
        have ie:=iv51 he hi hv src (fun h=>(hv3.2 h).2)
        simp only [Near,gSpec45] at hN
        obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
        have wr:3*w≤2*r+3*i-4*v-b:=by linarith
        rcases hG with g|g|g
        · rcases hY1 g with d|d|d|d
          · rcases hM with hm|hm <;> linarith
          · rcases hM with hm|hm <;> linarith
          · have rh:H≤2*(r+i):=by rcases hM with hm|hm <;> linarith
            have ev:H+2*e≤2*r+4*i:=by
              obtain ⟨l,hl⟩:=hv3.1
              clear * - hl hp rh he hi
              omega
            rcases hM with hm|hm <;> linarith
          rcases hM with hm|hm <;> linarith
        all_goals
          have aux:=hY0 (by clear * - g hH;omega)
          by_cases big:4*G-H<M
          · have:=hhi big
            rcases hM with hm|hm <;> linarith
          rcases hM with hm|hm <;> linarith
    · intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7 ρ n0 n1
      obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 q b0 bi so src sv hwr h2r h5 _ _ rfl rfl
      rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
      simp only [Weight.localPrice]
      norm_num [Range43] at range
      try
        have rg:H=512∨1024≤H:=range
        clear range
        rcases rg with range|range
      all_goals
        simp only [Main,gSpec45] at hmt ht
        have av:v≤a:=by clear * - hi hv ha va;by_cases h:v=1 <;> omega
        rcases hmc with g|g|g|g
        · first
          | have hwc:= w1_51 he hi hv ha ie va hy hy' hy3 (by clear * - hp g range;omega)
          | have hwc:= w2_51 he hi hv ha ie va hy hy' hy3 (by clear * - hp g range;omega)
          | have hwc:=w0_51 he hi hv ha ie va hy hy3
          obtain u|u|u|u|u|u|u|u:=ht g
          · linarith
          · linarith
          · linarith
          · first
            | have hh:= u2_51 he hi hv b0 bi ie hs0 av (by clear * - hp hwr g u range;omega)
            | have hh:= u4_51 he hi hv b0 bi ie hs0 av (by clear * - hp hwr g u range;omega)
            | have hh:= u6_51 he hi hv b0 bi ie hs0 av (by clear * - hp hwr g u range;omega)
            | have hh:= u8_51 he hi hv b0 bi ie hs0 av (by clear * - hp hwr g u range;omega)
            | skip
            linarith
          · linarith
          · first
            | have hh:= u2_51 he hi hv b0 bi ie hs0 av (by clear * - hp hwr g u range;omega)
            | have hh:= u4_51 he hi hv b0 bi ie hs0 av (by clear * - hp hwr g u range;omega)
            | have hh:= u6_51 he hi hv b0 bi ie hs0 av (by clear * - hp hwr g u range;omega)
            | have hh:= u8_51 he hi hv b0 bi ie hs0 av (by clear * - hp hwr g u range;omega)
            | skip
            linarith
          · linarith
          rcases h7 g u.1 with t|t
          · linarith
          linarith
        · have d:=hmt (by linarith)
          rcases hmt2 g.1 with u|u|u
          · linarith
          · linarith
          first
          | have hwc:= w1_51 he hi hv ha ie va hy hy' hy3 (by clear * - hp g range;omega)
          | have hwc:= w2_51 he hi hv ha ie va hy hy' hy3 (by clear * - hp g range;omega)
          | have hwc:=w0_51 he hi hv ha ie va hy hy3
          linarith
        · have d:=hmt (by linarith)
          rcases hmt3 g.1 with u|u|u
          · rcases u.2 with p|p <;> linarith
          all_goals linarith
        have d:=hmt (by linarith)
        linarith

theorem Point39.validRate51_1 : Valid49 32 gSpec45 ⟨3769,5000,2331,2889,8740,456,378,0,0,0,17538,7628,0,17037,153⟩ 51:=gBundle51.1

theorem Point39.validRate51_2 : Valid49 256 gSpec45 ⟨5715,8000,3610,4244,13715,303,413,0,0,0,16435,14867,0,12480,288⟩ 73:=gBundle51.2.1

theorem Point39.validRate51_3 : Valid49 256 gSpec45 ⟨2045,3000,1296,1587,5045,101,156,0,0,0,6318,6351,0,0,107⟩ 39:=gBundle51.2.2.1

theorem Point39.validRate51_4 : Valid49 256 gSpec45 ⟨5540,8000,3527,4241,13540,309,410,0,0,0,22827,13360,122,13861,289⟩ 97:=gBundle51.2.2.2.1

theorem Point39.validRate51_5 : Valid49 256 gSpec45 ⟨5524,8000,3489,4235,13524,268,416,2,0,0,19045,30154,13138,17,285⟩ 96:=gBundle51.2.2.2.2.1

theorem Point39.validRate51_6 : Valid49 512 gSpec45 ⟨2152,3000,1350,1600,5152,110,157,0,0,0,10304,4045,0,10220,108⟩ 27:=gBundle51.2.2.2.2.2.1

theorem Point39.validRate51_7 : Valid49 0 gSpec45 ⟨2141,3000,1337,1593,5141,93,153,0,0,0,9942,4986,0,0,109⟩ 28:=gBundle51.2.2.2.2.2.2.1

theorem Point39.validRate51_8 : Valid49 512 gSpec45 ⟨2114,3000,1331,1600,5114,110,157,0,0,0,5434,12174,8057,10182,108⟩ 32:=gBundle51.2.2.2.2.2.2.2.1

theorem Point39.validRate51_9 : Valid49 1024 gSpec45 ⟨2063,3000,1310,1589,5063,104,152,0,0,0,8497,18362,13398,6505,109⟩ 37:=gBundle51.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_10 : Valid49 32 gSpec45 ⟨4069,5000,2490,2790,9069,371,285,1,0,0,17231,6616,1,11600,183⟩ 2:=gBundle51.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_11 : Valid49 32 gSpec45 ⟨3253,4000,1997,2223,7253,296,225,0,0,0,13389,7944,2600,9154,147⟩ 0:=gBundle51.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_12 : Valid49 64 gSpec45 ⟨7440,10000,4812,5268,17440,640,486,1,0,0,23150,23600,8313,22612,369⟩ 71:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_13 : Valid49 128 gSpec45 ⟨7286,10000,4541,5390,17286,424,533,0,0,0,21188,41536,25013,21114,362⟩ 92:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_14 : Valid49 128 gSpec45 ⟨4522,6000,2809,3225,10522,259,318,0,0,0,12185,16192,6062,12135,217⟩ 32:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_15 : Valid49 128 gSpec45 ⟨6908,10000,4313,5423,16908,391,548,0,0,0,17977,31177,13731,17951,359⟩ 149:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_16 : Valid49 256 gSpec45 ⟨0,3000,616,1266,3000,314,42,213,0,0,6000,30000,30000,28597,51⟩ 581:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_17 : Valid49 256 gSpec45 ⟨2135,3000,1350,1593,5135,118,153,0,0,0,7536,6219,1640,6200,109⟩ 30:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_27 : Valid49 32 gSpec45 ⟨2356,3000,1464,1721,4603,289,227,1,0,0,10712,12566,8746,9951,90⟩ 0:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_28 : Valid49 64 gSpec45 ⟨2176,3000,1412,1584,5176,190,147,2,0,0,6980,6960,1996,6764,110⟩ 32:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Point39.validRate51_40 : Valid49 64 gSpec45 ⟨2149,3000,1338,1560,5149,72,144,4,0,0,6665,7120,656,1,108⟩ 32:=gBundle51.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
