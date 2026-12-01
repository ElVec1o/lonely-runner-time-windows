import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K043
noncomputable def t138_1 : List Tri := [⟨0,2,2⟩,⟨0,4,4⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨0,8,8⟩,⟨2,4,2⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨4,8,4⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨0,8,7⟩,⟨0,6,5⟩,⟨2,8,5⟩,⟨0,5,4⟩,⟨0,4,3⟩,⟨0,8,6⟩,⟨2,6,3⟩,⟨4,8,3⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨0,2,1⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨0,5,2⟩,⟨0,8,3⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨0,4,1⟩,⟨0,8,2⟩,⟨2,6,1⟩,⟨4,8,1⟩,⟨0,5,1⟩,⟨0,6,1⟩,⟨2,8,1⟩,⟨0,8,1⟩]
noncomputable def c0 : Cf := ⟨138, 52, 2, 1, 420, t138_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def c1 : Cf := ⟨138, 56, 2, 1, 420, t138_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def c2 : Cf := ⟨138, 112, 2, 1, 420, t138_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def c3 : Cf := ⟨138, 176, 2, 1, 420, t138_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def t139_1 : List Tri := [⟨2,4,2⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨4,8,4⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨2,8,5⟩,⟨2,6,3⟩,⟨4,8,3⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨2,4,1⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨2,6,1⟩,⟨4,8,1⟩,⟨2,8,1⟩]
noncomputable def c4 : Cf := ⟨139, 48, 2, 1, 30, t139_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def t141_1 : List Tri := [⟨1,4,3⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨1,8,7⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨4,8,4⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨1,8,6⟩,⟨1,6,4⟩,⟨1,5,3⟩,⟨4,8,3⟩,⟨1,8,5⟩,⟨1,4,2⟩,⟨5,8,2⟩,⟨1,6,3⟩,⟨1,8,4⟩,⟨1,5,2⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨1,8,3⟩,⟨1,6,2⟩,⟨1,4,1⟩,⟨5,8,1⟩,⟨1,8,2⟩,⟨1,5,1⟩,⟨4,8,1⟩,⟨1,6,1⟩,⟨1,8,1⟩]
noncomputable def c5 : Cf := ⟨141, 48, 2, 1, 60, t141_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def t142_1 : List Tri := [⟨0,4,4⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨0,8,8⟩,⟨4,5,1⟩,⟨4,6,2⟩,⟨4,8,4⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨0,8,7⟩,⟨0,6,5⟩,⟨0,5,4⟩,⟨0,4,3⟩,⟨0,8,6⟩,⟨4,8,3⟩,⟨0,6,4⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨0,4,2⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨4,6,1⟩,⟨4,8,2⟩,⟨6,8,1⟩,⟨0,5,2⟩,⟨0,8,3⟩,⟨0,6,2⟩,⟨5,8,1⟩,⟨0,4,1⟩,⟨0,8,2⟩,⟨4,8,1⟩,⟨0,5,1⟩,⟨0,6,1⟩,⟨0,8,1⟩]
noncomputable def c6 : Cf := ⟨142, 48, 2, 1, 420, t142_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def t145_1 : List Tri := [⟨1,2,1⟩,⟨1,3,2⟩,⟨1,5,4⟩,⟨1,6,5⟩,⟨1,8,7⟩,⟨2,3,1⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨3,8,5⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨1,8,6⟩,⟨2,8,5⟩,⟨1,6,4⟩,⟨3,8,4⟩,⟨1,5,3⟩,⟨2,6,3⟩,⟨1,8,5⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨3,6,2⟩,⟨5,8,2⟩,⟨1,6,3⟩,⟨3,8,3⟩,⟨1,8,4⟩,⟨1,3,1⟩,⟨1,5,2⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨3,5,1⟩,⟨6,8,1⟩,⟨1,8,3⟩,⟨1,6,2⟩,⟨3,8,2⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨3,6,1⟩,⟨5,8,1⟩,⟨1,8,2⟩,⟨1,5,1⟩,⟨2,6,1⟩,⟨1,6,1⟩,⟨3,8,1⟩,⟨2,8,1⟩,⟨1,8,1⟩]
noncomputable def c7 : Cf := ⟨145, 38, 2, 1, 60, t145_1, []⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def t146_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,5,5⟩,⟨0,6,6⟩,⟨0,8,8⟩,⟨2,3,1⟩,⟨2,5,3⟩,⟨2,6,4⟩,⟨2,8,6⟩,⟨3,5,2⟩,⟨3,6,3⟩,⟨3,8,5⟩,⟨5,6,1⟩,⟨5,8,3⟩,⟨6,8,2⟩,⟨0,8,7⟩,⟨0,6,5⟩,⟨2,8,5⟩,⟨0,5,4⟩,⟨3,8,4⟩,⟨0,8,6⟩,⟨2,6,3⟩,⟨0,3,2⟩,⟨0,6,4⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨3,6,2⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨3,8,3⟩,⟨0,2,1⟩,⟨0,6,3⟩,⟨0,8,4⟩,⟨2,6,2⟩,⟨2,8,3⟩,⟨3,5,1⟩,⟨6,8,1⟩,⟨0,5,2⟩,⟨3,8,2⟩,⟨0,8,3⟩,⟨0,3,1⟩,⟨0,6,2⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨3,6,1⟩,⟨5,8,1⟩,⟨0,8,2⟩,⟨2,6,1⟩,⟨0,5,1⟩,⟨3,8,1⟩,⟨0,6,1⟩,⟨2,8,1⟩,⟨0,8,1⟩]
noncomputable def c8 : Cf := ⟨146, 38, 2, 1, 420, t146_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, trivial⟩
end J8.Run.K043
