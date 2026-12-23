import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111001100 : BernAllVtxCert := (.splitP (.splitQ (.vertex 376697855) (.splitZ (.vertex 309852159) (.vertex 443806719))) (.splitQ (.splitZ (.vertex 351534079) (.vertex 477361151)) (.splitZ (.vertex 510915583) (.vertex 427553791))))
theorem AllVertexPart_r111001100 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111001100 _ (by decide +kernel)
#print axioms AllVertexPart_r111001100
private def cert_AllVertexPart_r1110011010 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 385348607) (.splitE (.vertex 510915583) (.splitP (.splitQ (.vertex 519569407) (.vertex 309852159)) (.vertex 477887487)))) (.splitZ (.vertex 309852159) (.vertex 460584959)))
theorem AllVertexPart_r1110011010 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨211106232532992,246290604621824⟩,⟨211106232532992,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110011010 _ (by decide +kernel)
#print axioms AllVertexPart_r1110011010
end FourBernoulliIntervals
