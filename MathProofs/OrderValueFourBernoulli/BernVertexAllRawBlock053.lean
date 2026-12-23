import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011011000 : BernAllVtxCert := (.splitP (.splitQ (.vertex 1425275903) (.splitZ (.vertex 385088511) (.vertex 351534079))) (.splitQ (.vertex 1425275903) (.splitZ (.vertex 351534079) (.vertex 485751807))))
theorem AllVertexPart_r011011000 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011011000 _ (by decide +kernel)
#print axioms AllVertexPart_r011011000
private def cert_AllVertexPart_r011011001 : BernAllVtxCert := (.splitP (.splitQ (.vertex 1425275903) (.vertex 385088511)) (.splitQ (.vertex 1425275903) (.splitZ (.vertex 351534079) (.vertex 485751807))))
theorem AllVertexPart_r011011001 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011011001 _ (by decide +kernel)
#print axioms AllVertexPart_r011011001
private def cert_AllVertexPart_r011011010 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 1560017919) .sym) (.splitZ (.vertex 477887487) .sym)) .sym)
theorem AllVertexPart_r011011010 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011011010 _ (by decide +kernel)
#print axioms AllVertexPart_r011011010
end FourBernoulliIntervals
