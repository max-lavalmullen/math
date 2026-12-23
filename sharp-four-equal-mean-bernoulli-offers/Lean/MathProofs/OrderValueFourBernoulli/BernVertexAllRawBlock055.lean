import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011011101 : BernAllVtxCert := (.splitP (.splitQ (.vertex 376697855) (.splitZ (.vertex 309588991) (.vertex 443806719))) (.splitQ (.splitZ (.vertex 343143423) (.vertex 477361151)) (.vertex 410252287)))
theorem AllVertexPart_r011011101 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011011101 _ (by decide +kernel)
#print axioms AllVertexPart_r011011101
private def cert_AllVertexPart_r011011110 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 427553791) .sym) (.splitZ (.vertex 461108223) .sym)) .sym)
theorem AllVertexPart_r011011110 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011011110 _ (by decide +kernel)
#print axioms AllVertexPart_r011011110
private def cert_AllVertexPart_r011011111 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 427553791) .sym) (.splitZ (.vertex 461108223) .sym)) .sym)
theorem AllVertexPart_r011011111 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011011111 _ (by decide +kernel)
#print axioms AllVertexPart_r011011111
end FourBernoulliIntervals
