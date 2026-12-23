import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011001000010010010 : BernAllVtxCert := (.splitQ (.vertex 385088511) (.vertex 385086463))
theorem AllVertexPart_r011001000010010010 : eq4AllCover ⟨⟨8796093022208,17592186044416⟩,⟨228698418577408,237494511599616⟩,⟨175921860444160,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000010010010 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000010010010
private def cert_AllVertexPart_r0110010000100100110 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.splitQ (.vertex 351534079) (.vertex 351532031))) (.splitP (.splitQ (.vertex 351534079) (.vertex 351532031)) (.vertex 351534079))) (.vertex 351534079))
theorem AllVertexPart_r0110010000100100110 : eq4AllCover ⟨⟨8796093022208,17592186044416⟩,⟨237494511599616,246290604621824⟩,⟨175921860444160,184717953466368⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010000100100110 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010000100100110
private def cert_AllVertexPart_r0110010000100100111 : BernAllVtxCert := (.vertex 351532031)
theorem AllVertexPart_r0110010000100100111 : eq4AllCover ⟨⟨8796093022208,17592186044416⟩,⟨237494511599616,246290604621824⟩,⟨184717953466368,193514046488576⟩,⟨0,17592186044416⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010000100100111 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010000100100111
private def cert_AllVertexPart_r0110010000100101 : BernAllVtxCert := (.splitE (.vertex 343143423) (.vertex 351532031))
theorem AllVertexPart_r0110010000100101 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨228698418577408,246290604621824⟩,⟨175921860444160,193514046488576⟩,⟨17592186044416,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110010000100101 _ (by decide +kernel)
#print axioms AllVertexPart_r0110010000100101
private def cert_AllVertexPart_r011001000010011 : BernAllVtxCert := (.vertex 376697855)
theorem AllVertexPart_r011001000010011 : eq4AllCover ⟨⟨0,17592186044416⟩,⟨228698418577408,246290604621824⟩,⟨193514046488576,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011001000010011 _ (by decide +kernel)
#print axioms AllVertexPart_r011001000010011
private def cert_AllVertexPart_r01100100001010 : BernAllVtxCert := (.splitQ (.vertex 385086463) (.vertex 376697855))
theorem AllVertexPart_r01100100001010 : eq4AllCover ⟨⟨17592186044416,35184372088832⟩,⟨211106232532992,228698418577408⟩,⟨175921860444160,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100100001010 _ (by decide +kernel)
#print axioms AllVertexPart_r01100100001010
end FourBernoulliIntervals
