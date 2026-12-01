import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K040
noncomputable def t86_1 : List Tri := [⟨0,3,3⟩,⟨0,5,5⟩,⟨0,7,7⟩,⟨0,8,8⟩,⟨3,5,2⟩,⟨3,7,4⟩,⟨3,8,5⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨0,8,7⟩,⟨0,7,6⟩,⟨0,5,4⟩,⟨3,8,4⟩,⟨0,8,6⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨3,8,3⟩,⟨0,7,4⟩,⟨0,8,4⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨3,8,2⟩,⟨0,8,3⟩,⟨0,3,1⟩,⟨5,8,1⟩,⟨0,7,2⟩,⟨0,8,2⟩,⟨3,7,1⟩,⟨0,5,1⟩,⟨3,8,1⟩,⟨0,7,1⟩,⟨0,8,1⟩]
noncomputable def c0 : Cf := ⟨86, 160, 2, 1, 420, t86_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def c1 : Cf := ⟨86, 192, 2, 1, 420, t86_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def t87_1 : List Tri := [⟨3,5,2⟩,⟨3,7,4⟩,⟨3,8,5⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨3,8,4⟩,⟨3,7,3⟩,⟨5,8,2⟩,⟨3,8,3⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨3,8,2⟩,⟨5,8,1⟩,⟨3,7,1⟩,⟨3,8,1⟩]
noncomputable def c2 : Cf := ⟨87, 128, 2, 1, 12, t87_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def t89_1 : List Tri := [⟨1,2,1⟩,⟨1,5,4⟩,⟨1,7,6⟩,⟨1,8,7⟩,⟨2,5,3⟩,⟨2,7,5⟩,⟨2,8,6⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨1,8,6⟩,⟨1,7,5⟩,⟨2,8,5⟩,⟨2,7,4⟩,⟨1,5,3⟩,⟨1,8,5⟩,⟨1,7,4⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨2,7,3⟩,⟨1,8,4⟩,⟨1,5,2⟩,⟨1,7,3⟩,⟨2,8,3⟩,⟨5,7,1⟩,⟨1,8,3⟩,⟨2,7,2⟩,⟨1,7,2⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨1,8,2⟩,⟨1,5,1⟩,⟨2,7,1⟩,⟨1,7,1⟩,⟨2,8,1⟩,⟨1,8,1⟩]
noncomputable def c3 : Cf := ⟨89, 130, 2, 1, 60, t89_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def t90_1 : List Tri := [⟨0,2,2⟩,⟨0,5,5⟩,⟨0,7,7⟩,⟨0,8,8⟩,⟨2,5,3⟩,⟨2,7,5⟩,⟨2,8,6⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨0,8,7⟩,⟨0,7,6⟩,⟨2,8,5⟩,⟨0,5,4⟩,⟨2,7,4⟩,⟨0,8,6⟩,⟨0,7,5⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨2,7,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,8,4⟩,⟨2,8,3⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨2,7,2⟩,⟨0,8,3⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨0,7,2⟩,⟨0,8,2⟩,⟨0,5,1⟩,⟨2,7,1⟩,⟨2,8,1⟩,⟨0,7,1⟩,⟨0,8,1⟩]
noncomputable def c4 : Cf := ⟨90, 130, 2, 1, 420, t90_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def c5 : Cf := ⟨90, 132, 2, 1, 420, t90_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def c6 : Cf := ⟨90, 136, 2, 1, 420, t90_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def c7 : Cf := ⟨90, 144, 2, 1, 420, t90_1, []⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def c8 : Cf := ⟨90, 160, 2, 1, 420, t90_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def c9 : Cf := ⟨90, 192, 2, 1, 420, t90_1, []⟩
theorem ok9 : CfOk c9 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk9 : checkCf SB SA c9 = true := by decide +kernel
noncomputable def t91_1 : List Tri := [⟨2,5,3⟩,⟨2,7,5⟩,⟨2,8,6⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨2,8,5⟩,⟨2,7,4⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨2,7,3⟩,⟨2,8,3⟩,⟨5,7,1⟩,⟨2,7,2⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨2,7,1⟩,⟨2,8,1⟩]
noncomputable def c10 : Cf := ⟨91, 128, 2, 1, 60, t91_1, []⟩
theorem ok10 : CfOk c10 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk10 : checkCf SB SA c10 = true := by decide +kernel
noncomputable def t93_1 : List Tri := [⟨1,5,4⟩,⟨1,7,6⟩,⟨1,8,7⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨1,8,6⟩,⟨1,7,5⟩,⟨1,5,3⟩,⟨1,8,5⟩,⟨1,7,4⟩,⟨5,8,2⟩,⟨1,8,4⟩,⟨1,5,2⟩,⟨1,7,3⟩,⟨5,7,1⟩,⟨1,8,3⟩,⟨1,7,2⟩,⟨5,8,1⟩,⟨1,8,2⟩,⟨1,5,1⟩,⟨1,7,1⟩,⟨1,8,1⟩]
noncomputable def c11 : Cf := ⟨93, 128, 2, 1, 60, t93_1, []⟩
theorem ok11 : CfOk c11 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk11 : checkCf SB SA c11 = true := by decide +kernel
noncomputable def t94_1 : List Tri := [⟨0,5,5⟩,⟨0,7,7⟩,⟨0,8,8⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨0,8,7⟩,⟨0,7,6⟩,⟨0,5,4⟩,⟨0,8,6⟩,⟨0,7,5⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨0,7,4⟩,⟨0,8,4⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨0,8,3⟩,⟨5,8,1⟩,⟨0,7,2⟩,⟨0,8,2⟩,⟨0,5,1⟩,⟨0,7,1⟩,⟨0,8,1⟩]
noncomputable def c12 : Cf := ⟨94, 128, 2, 1, 420, t94_1, []⟩
theorem ok12 : CfOk c12 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk12 : checkCf SB SA c12 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, trivial⟩
end J8.Run.K040
