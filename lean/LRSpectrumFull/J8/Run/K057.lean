import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K057
noncomputable def t274_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨0,7,7⟩,⟨2,3,1⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨2,7,5⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨3,7,4⟩,⟨5,6,1⟩,⟨5,7,2⟩,⟨6,7,1⟩,⟨0,7,6⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨2,7,4⟩,⟨2,6,3⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨3,6,2⟩,⟨0,5,3⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,6,3⟩,⟨2,6,2⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨2,7,2⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨3,6,1⟩,⟨0,7,2⟩,⟨2,6,1⟩,⟨3,7,1⟩,⟨0,5,1⟩,⟨2,7,1⟩,⟨0,6,1⟩,⟨0,7,1⟩]
noncomputable def c0 : Cf := ⟨274, 100, 2, 1, 60, t274_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def t277_1 : List Tri := [⟨1,3,2⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨1,7,6⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨3,7,4⟩,⟨5,6,1⟩,⟨5,7,2⟩,⟨6,7,1⟩,⟨1,7,5⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨3,7,3⟩,⟨1,7,4⟩,⟨3,6,2⟩,⟨1,6,3⟩,⟨1,3,1⟩,⟨1,5,2⟩,⟨1,7,3⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨1,6,2⟩,⟨1,7,2⟩,⟨3,6,1⟩,⟨1,5,1⟩,⟨3,7,1⟩,⟨1,6,1⟩,⟨1,7,1⟩]
noncomputable def c1 : Cf := ⟨277, 96, 2, 1, 60, t277_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def t278_1 : List Tri := [⟨0,3,3⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨0,7,7⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨3,7,4⟩,⟨5,6,1⟩,⟨5,7,2⟩,⟨6,7,1⟩,⟨0,7,6⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨3,6,2⟩,⟨0,5,3⟩,⟨0,7,4⟩,⟨0,6,3⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨3,6,1⟩,⟨0,7,2⟩,⟨3,7,1⟩,⟨0,5,1⟩,⟨0,6,1⟩,⟨0,7,1⟩]
noncomputable def c2 : Cf := ⟨278, 96, 2, 1, 60, t278_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def t282_1 : List Tri := [⟨0,2,2⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨0,7,7⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨2,7,5⟩,⟨5,6,1⟩,⟨5,7,2⟩,⟨6,7,1⟩,⟨0,7,6⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨2,7,4⟩,⟨2,6,3⟩,⟨0,7,5⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨0,5,3⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,6,3⟩,⟨2,6,2⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨2,7,2⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨0,7,2⟩,⟨2,6,1⟩,⟨0,5,1⟩,⟨2,7,1⟩,⟨0,6,1⟩,⟨0,7,1⟩]
noncomputable def c3 : Cf := ⟨282, 96, 2, 1, 60, t282_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def t290_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,4,4⟩,⟨0,6,6⟩,⟨0,7,7⟩,⟨2,3,1⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨2,7,5⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨3,7,4⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨6,7,1⟩,⟨0,7,6⟩,⟨0,6,5⟩,⟨2,7,4⟩,⟨0,4,3⟩,⟨2,6,3⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨3,6,2⟩,⟨4,7,2⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨3,7,2⟩,⟨4,6,1⟩,⟨0,7,3⟩,⟨2,7,2⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨3,6,1⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨2,6,1⟩,⟨3,7,1⟩,⟨2,7,1⟩,⟨0,6,1⟩,⟨0,7,1⟩]
noncomputable def c4 : Cf := ⟨290, 76, 2, 1, 60, t290_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def t293_1 : List Tri := [⟨1,3,2⟩,⟨1,4,3⟩,⟨1,6,5⟩,⟨1,7,6⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨3,7,4⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨6,7,1⟩,⟨1,7,5⟩,⟨1,6,4⟩,⟨3,7,3⟩,⟨1,4,2⟩,⟨1,7,4⟩,⟨3,6,2⟩,⟨4,7,2⟩,⟨1,6,3⟩,⟨1,3,1⟩,⟨1,7,3⟩,⟨3,7,2⟩,⟨4,6,1⟩,⟨1,6,2⟩,⟨1,4,1⟩,⟨1,7,2⟩,⟨3,6,1⟩,⟨4,7,1⟩,⟨3,7,1⟩,⟨1,6,1⟩,⟨1,7,1⟩]
noncomputable def c5 : Cf := ⟨293, 72, 2, 1, 60, t293_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def t294_1 : List Tri := [⟨0,3,3⟩,⟨0,4,4⟩,⟨0,6,6⟩,⟨0,7,7⟩,⟨3,4,1⟩,⟨3,6,3⟩,⟨3,7,4⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨6,7,1⟩,⟨0,7,6⟩,⟨0,6,5⟩,⟨0,4,3⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨3,6,2⟩,⟨4,7,2⟩,⟨0,7,4⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨3,7,2⟩,⟨4,6,1⟩,⟨0,7,3⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨3,6,1⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨3,7,1⟩,⟨0,6,1⟩,⟨0,7,1⟩]
noncomputable def c6 : Cf := ⟨294, 72, 2, 1, 60, t294_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def t297_1 : List Tri := [⟨1,2,1⟩,⟨1,4,3⟩,⟨1,6,5⟩,⟨1,7,6⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨2,7,5⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨6,7,1⟩,⟨1,7,5⟩,⟨1,6,4⟩,⟨2,7,4⟩,⟨2,6,3⟩,⟨1,4,2⟩,⟨1,7,4⟩,⟨4,7,2⟩,⟨1,6,3⟩,⟨2,7,3⟩,⟨1,7,3⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨4,6,1⟩,⟨1,6,2⟩,⟨2,7,2⟩,⟨1,4,1⟩,⟨1,7,2⟩,⟨4,7,1⟩,⟨2,6,1⟩,⟨1,6,1⟩,⟨2,7,1⟩,⟨1,7,1⟩]
noncomputable def c7 : Cf := ⟨297, 66, 2, 1, 60, t297_1, []⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def t298_1 : List Tri := [⟨0,2,2⟩,⟨0,4,4⟩,⟨0,6,6⟩,⟨0,7,7⟩,⟨2,4,2⟩,⟨2,6,4⟩,⟨2,7,5⟩,⟨4,6,2⟩,⟨4,7,3⟩,⟨6,7,1⟩,⟨0,7,6⟩,⟨0,6,5⟩,⟨2,7,4⟩,⟨0,4,3⟩,⟨2,6,3⟩,⟨0,7,5⟩,⟨0,6,4⟩,⟨4,7,2⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨4,6,1⟩,⟨0,7,3⟩,⟨2,7,2⟩,⟨0,6,2⟩,⟨4,7,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨2,6,1⟩,⟨2,7,1⟩,⟨0,6,1⟩,⟨0,7,1⟩]
noncomputable def c8 : Cf := ⟨298, 66, 2, 1, 60, t298_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def c9 : Cf := ⟨298, 68, 2, 1, 60, t298_1, []⟩
theorem ok9 : CfOk c9 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk9 : checkCf SB SA c9 = true := by decide +kernel
noncomputable def c10 : Cf := ⟨298, 72, 2, 1, 60, t298_1, []⟩
theorem ok10 : CfOk c10 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk10 : checkCf SB SA c10 = true := by decide +kernel
noncomputable def c11 : Cf := ⟨298, 80, 2, 1, 60, t298_1, []⟩
theorem ok11 : CfOk c11 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk11 : checkCf SB SA c11 = true := by decide +kernel
noncomputable def c12 : Cf := ⟨298, 96, 2, 1, 60, t298_1, []⟩
theorem ok12 : CfOk c12 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk12 : checkCf SB SA c12 = true := by decide +kernel
noncomputable def c13 : Cf := ⟨298, 192, 2, 1, 60, t298_1, []⟩
theorem ok13 : CfOk c13 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk13 : checkCf SB SA c13 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13, trivial⟩
end J8.Run.K057
