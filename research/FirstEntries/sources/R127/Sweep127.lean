module
public import Start127
@[expose] public section
namespace R127
open CollatzLocal.Narrow
set_option maxHeartbeats 4000000
private theorem g293 : CubeGain 202 8 4 1 := checked_cube (by decide +kernel)
private theorem g284 : CubeGain 193 8 91 24 := checked_cube (by decide +kernel)
private theorem g275 : CubeGain 184 8 18 5 := checked_cube (by decide +kernel)
private theorem g266 : CubeGain 175 8 167 49 := checked_cube (by decide +kernel)
private theorem g258 : CubeGain 167 8 123 38 := checked_cube (by decide +kernel)
private theorem g251 : CubeGain 160 8 105 34 := checked_cube (by decide +kernel)
private theorem g244 : CubeGain 153 8 191 65 := checked_cube (by decide +kernel)
private theorem g237 : CubeGain 146 8 53 19 := checked_cube (by decide +kernel)
private theorem phase1 : Lower 5244 36 8 10491 25049085 0 4522695 := by
  have h8 : Lower 5244 36 8 10491 25049085 8 2380097 := lower_last (D:=293) g293 (by decide +kernel)
  have h7 : Lower 5244 36 8 10491 25049085 7 2921285 := lower_switch (D:=293) g293 h8 (by decide +kernel)
  have h6 : Lower 5244 36 8 10491 25049085 6 3317834 := lower_switch (D:=284) g284 h7 (by decide +kernel)
  have h5 : Lower 5244 36 8 10491 25049085 5 3619468 := lower_switch (D:=275) g275 h6 (by decide +kernel)
  have h4 : Lower 5244 36 8 10491 25049085 4 3861420 := lower_switch (D:=266) g266 h5 (by decide +kernel)
  have h3 : Lower 5244 36 8 10491 25049085 3 4062208 := lower_switch (D:=258) g258 h4 (by decide +kernel)
  have h2 : Lower 5244 36 8 10491 25049085 2 4232319 := lower_switch (D:=251) g251 h3 (by decide +kernel)
  have h1 : Lower 5244 36 8 10491 25049085 1 4383467 := lower_switch (D:=244) g244 h2 (by decide +kernel)
  have h0 : Lower 5244 36 8 10491 25049085 0 4522695 := lower_switch (D:=237) g237 h1 (by decide +kernel)
  exact h0
private theorem g259 : CubeGain 168 8 88 27 := checked_cube (by decide +kernel)
private theorem g252 : CubeGain 161 8 199 64 := checked_cube (by decide +kernel)
private theorem g246 : CubeGain 155 8 161 54 := checked_cube (by decide +kernel)
private theorem g240 : CubeGain 149 8 97 34 := checked_cube (by decide +kernel)
private theorem g234 : CubeGain 143 8 139 51 := checked_cube (by decide +kernel)
private theorem g229 : CubeGain 138 8 55 21 := checked_cube (by decide +kernel)
private theorem g223 : CubeGain 132 8 269 108 := checked_cube (by decide +kernel)
private theorem phase2 : Lower 5790 42 8 11331 29571780 0 5657948 := by
  have h8 : Lower 5790 42 8 11331 29571780 8 3404127 := lower_last (D:=266) g266 (by decide +kernel)
  have h7 : Lower 5790 42 8 11331 29571780 7 3961715 := lower_switch (D:=266) g266 h8 (by decide +kernel)
  have h6 : Lower 5790 42 8 11331 29571780 6 4377049 := lower_switch (D:=259) g259 h7 (by decide +kernel)
  have h5 : Lower 5790 42 8 11331 29571780 5 4699448 := lower_switch (D:=252) g252 h6 (by decide +kernel)
  have h4 : Lower 5790 42 8 11331 29571780 4 4955504 := lower_switch (D:=246) g246 h5 (by decide +kernel)
  have h3 : Lower 5790 42 8 11331 29571780 3 5167927 := lower_switch (D:=240) g240 h4 (by decide +kernel)
  have h2 : Lower 5790 42 8 11331 29571780 2 5351119 := lower_switch (D:=234) g234 h3 (by decide +kernel)
  have h1 : Lower 5790 42 8 11331 29571780 1 5509697 := lower_switch (D:=229) g229 h2 (by decide +kernel)
  have h0 : Lower 5790 42 8 11331 29571780 0 5657948 := lower_switch (D:=223) g223 h1 (by decide +kernel)
  exact h0
private theorem g257 : CubeGain 166 8 164 51 := checked_cube (by decide +kernel)
private theorem g245 : CubeGain 154 8 74 25 := checked_cube (by decide +kernel)
private theorem g225 : CubeGain 134 8 38 15 := checked_cube (by decide +kernel)
private theorem phase3 : Lower 6388 46 7 12032 35229728 0 6714947 := by
  have h7 : Lower 6388 46 7 12032 35229728 7 4534915 := lower_last (D:=257) g257 (by decide +kernel)
  have h6 : Lower 6388 46 7 12032 35229728 6 5097871 := lower_switch (D:=257) g257 h7 (by decide +kernel)
  have h5 : Lower 6388 46 7 12032 35229728 5 5523081 := lower_switch (D:=251) g251 h6 (by decide +kernel)
  have h4 : Lower 6388 46 7 12032 35229728 4 5856974 := lower_switch (D:=245) g245 h5 (by decide +kernel)
  have h3 : Lower 6388 46 7 12032 35229728 3 6123834 := lower_switch (D:=240) g240 h4 (by decide +kernel)
  have h2 : Lower 6388 46 7 12032 35229728 2 6351673 := lower_switch (D:=234) g234 h3 (by decide +kernel)
  have h1 : Lower 6388 46 7 12032 35229728 1 6547325 := lower_switch (D:=229) g229 h2 (by decide +kernel)
  have h0 : Lower 6388 46 7 12032 35229728 0 6714947 := lower_switch (D:=225) g225 h1 (by decide +kernel)
  exact h0
private theorem g241 : CubeGain 150 8 23 8 := checked_cube (by decide +kernel)
private theorem g236 : CubeGain 145 8 191 69 := checked_cube (by decide +kernel)
private theorem g232 : CubeGain 141 8 279 104 := checked_cube (by decide +kernel)
private theorem g227 : CubeGain 136 8 273 106 := checked_cube (by decide +kernel)
private theorem g219 : CubeGain 128 8 255 106 := checked_cube (by decide +kernel)
private theorem phase4 : Lower 7064 52 7 13079 41944675 0 8223630 := by
  have h7 : Lower 7064 52 7 13079 41944675 7 5974494 := lower_last (D:=246) g246 (by decide +kernel)
  have h6 : Lower 7064 52 7 13079 41944675 6 6544005 := lower_switch (D:=246) g246 h7 (by decide +kernel)
  have h5 : Lower 7064 52 7 13079 41944675 5 6980148 := lower_switch (D:=241) g241 h6 (by decide +kernel)
  have h4 : Lower 7064 52 7 13079 41944675 4 7326202 := lower_switch (D:=236) g236 h5 (by decide +kernel)
  have h3 : Lower 7064 52 7 13079 41944675 3 7603273 := lower_switch (D:=232) g232 h4 (by decide +kernel)
  have h2 : Lower 7064 52 7 13079 41944675 2 7841454 := lower_switch (D:=227) g227 h3 (by decide +kernel)
  have h1 : Lower 7064 52 7 13079 41944675 1 8044471 := lower_switch (D:=223) g223 h2 (by decide +kernel)
  have h0 : Lower 7064 52 7 13079 41944675 0 8223630 := lower_switch (D:=219) g219 h1 (by decide +kernel)
  exact h0
private theorem g228 : CubeGain 137 8 335 129 := checked_cube (by decide +kernel)
private theorem g224 : CubeGain 133 8 314 125 := checked_cube (by decide +kernel)
private theorem g221 : CubeGain 130 8 71 29 := checked_cube (by decide +kernel)
private theorem g217 : CubeGain 126 8 26 11 := checked_cube (by decide +kernel)
private theorem phase5 : Lower 7818 58 6 14003 50168305 0 9912287 := by
  have h6 : Lower 7818 58 6 14003 50168305 6 7793240 := lower_last (D:=236) g236 (by decide +kernel)
  have h5 : Lower 7818 58 6 14003 50168305 5 8368755 := lower_switch (D:=236) g236 h6 (by decide +kernel)
  have h4 : Lower 7818 58 6 14003 50168305 4 8813595 := lower_switch (D:=232) g232 h5 (by decide +kernel)
  have h3 : Lower 7818 58 6 14003 50168305 3 9168674 := lower_switch (D:=228) g228 h4 (by decide +kernel)
  have h2 : Lower 7818 58 6 14003 50168305 2 9461060 := lower_switch (D:=224) g224 h3 (by decide +kernel)
  have h1 : Lower 7818 58 6 14003 50168305 1 9700438 := lower_switch (D:=221) g221 h2 (by decide +kernel)
  have h0 : Lower 7818 58 6 14003 50168305 0 9912287 := lower_switch (D:=217) g217 h1 (by decide +kernel)
  exact h0
private theorem g214 : CubeGain 123 8 285 124 := checked_cube (by decide +kernel)
private theorem g211 : CubeGain 120 8 181 81 := checked_cube (by decide +kernel)
private theorem phase6 : Lower 8676 66 6 15351 60080592 0 12220014 := by
  have h6 : Lower 8676 66 6 15351 60080592 6 10047477 := lower_last (D:=227) g227 (by decide +kernel)
  have h5 : Lower 8676 66 6 15351 60080592 5 10628424 := lower_switch (D:=227) g227 h6 (by decide +kernel)
  have h4 : Lower 8676 66 6 15351 60080592 4 11077856 := lower_switch (D:=224) g224 h5 (by decide +kernel)
  have h3 : Lower 8676 66 6 15351 60080592 3 11435265 := lower_switch (D:=221) g221 h4 (by decide +kernel)
  have h2 : Lower 8676 66 6 15351 60080592 2 11739393 := lower_switch (D:=217) g217 h3 (by decide +kernel)
  have h1 : Lower 8676 66 6 15351 60080592 1 11996930 := lower_switch (D:=214) g214 h2 (by decide +kernel)
  have h0 : Lower 8676 66 6 15351 60080592 0 12220014 := lower_switch (D:=211) g211 h1 (by decide +kernel)
  exact h0
private theorem g220 : CubeGain 129 8 216 89 := checked_cube (by decide +kernel)
private theorem g212 : CubeGain 121 8 300 133 := checked_cube (by decide +kernel)
private theorem phase7 : Lower 9625 73 5 16617 72300606 0 14680343 := by
  have h5 : Lower 9625 73 5 16617 72300606 5 12687726 := lower_last (D:=223) g223 (by decide +kernel)
  have h4 : Lower 9625 73 5 16617 72300606 4 13271030 := lower_switch (D:=223) g223 h5 (by decide +kernel)
  have h3 : Lower 9625 73 5 16617 72300606 3 13731938 := lower_switch (D:=220) g220 h4 (by decide +kernel)
  have h2 : Lower 9625 73 5 16617 72300606 2 14106094 := lower_switch (D:=217) g217 h3 (by decide +kernel)
  have h1 : Lower 9625 73 5 16617 72300606 1 14421873 := lower_switch (D:=214) g214 h2 (by decide +kernel)
  have h0 : Lower 9625 73 5 16617 72300606 0 14680343 := lower_switch (D:=212) g212 h1 (by decide +kernel)
  exact h0
private theorem g209 : CubeGain 118 8 57 26 := checked_cube (by decide +kernel)
private theorem g207 : CubeGain 116 8 316 147 := checked_cube (by decide +kernel)
private theorem g204 : CubeGain 113 8 73 35 := checked_cube (by decide +kernel)
private theorem phase8 : Lower 10717 84 4 18055 86980949 0 18138758 := by
  have h4 : Lower 10717 84 4 18055 86980949 4 16387468 := lower_last (D:=211) g211 (by decide +kernel)
  have h3 : Lower 10717 84 4 18055 86980949 3 16977884 := lower_switch (D:=211) g211 h4 (by decide +kernel)
  have h2 : Lower 10717 84 4 18055 86980949 2 17441179 := lower_switch (D:=209) g209 h3 (by decide +kernel)
  have h1 : Lower 10717 84 4 18055 86980949 1 17813823 := lower_switch (D:=207) g207 h2 (by decide +kernel)
  have h0 : Lower 10717 84 4 18055 86980949 0 18138758 := lower_switch (D:=204) g204 h1 (by decide +kernel)
  exact h0
private theorem g201 : CubeGain 110 8 93 46 := checked_cube (by decide +kernel)
private theorem g199 : CubeGain 108 8 275 139 := checked_cube (by decide +kernel)
private theorem g198 : CubeGain 107 8 182 93 := checked_cube (by decide +kernel)
private theorem g196 : CubeGain 105 8 90 47 := checked_cube (by decide +kernel)
private theorem phase9 : Lower 11991 98 4 20069 105119707 0 22771747 := by
  have h4 : Lower 11991 98 4 20069 105119707 4 21000446 := lower_last (D:=201) g201 (by decide +kernel)
  have h3 : Lower 11991 98 4 20069 105119707 3 21596611 := lower_switch (D:=201) g201 h4 (by decide +kernel)
  have h2 : Lower 11991 98 4 20069 105119707 2 22078027 := lower_switch (D:=199) g199 h3 (by decide +kernel)
  have h1 : Lower 11991 98 4 20069 105119707 1 22453778 := lower_switch (D:=198) g198 h2 (by decide +kernel)
  have h0 : Lower 11991 98 4 20069 105119707 0 22771747 := lower_switch (D:=196) g196 h1 (by decide +kernel)
  exact h0
theorem route {G : Finset ℕ} (h : Deficit G 2400 2376 305654 25049085) :
    Deficit G 2400 9591 436682 127891454 := by
  have h0 := h
  have h1 : Deficit G 2400 2844 316145 29571780 := sweep_step (b:=36) (p:=8) (T:=10491) (v:=4522695) (sweepLaw G) long_polygon h0 phase1 (by decide)
  have h2 : Deficit G 2400 3390 327476 35229728 := sweep_step (b:=42) (p:=8) (T:=11331) (v:=5657948) (sweepLaw G) long_polygon h1 phase2 (by decide)
  have h3 : Deficit G 2400 3988 339508 41944675 := sweep_step (b:=46) (p:=7) (T:=12032) (v:=6714947) (sweepLaw G) long_polygon h2 phase3 (by decide)
  have h4 : Deficit G 2400 4664 352587 50168305 := sweep_step (b:=52) (p:=7) (T:=13079) (v:=8223630) (sweepLaw G) long_polygon h3 phase4 (by decide)
  have h5 : Deficit G 2400 5418 366590 60080592 := sweep_step (b:=58) (p:=6) (T:=14003) (v:=9912287) (sweepLaw G) long_polygon h4 phase5 (by decide)
  have h6 : Deficit G 2400 6276 381941 72300606 := sweep_step (b:=66) (p:=6) (T:=15351) (v:=12220014) (sweepLaw G) long_polygon h5 phase6 (by decide)
  have h7 : Deficit G 2400 7225 398558 86980949 := sweep_step (b:=73) (p:=5) (T:=16617) (v:=14680343) (sweepLaw G) long_polygon h6 phase7 (by decide)
  have h8 : Deficit G 2400 8317 416613 105119707 := sweep_step (b:=84) (p:=4) (T:=18055) (v:=18138758) (sweepLaw G) long_polygon h7 phase8 (by decide)
  have h9 : Deficit G 2400 9591 436682 127891454 := sweep_step (b:=98) (p:=4) (T:=20069) (v:=22771747) (sweepLaw G) long_polygon h8 phase9 (by decide)
  exact h9
#print axioms route
end R127
end
